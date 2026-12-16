"""Exact minimum vertex cover sizes for a batch of small undirected graphs.

Reads the single batch file handed over in /input (or the directory named
by MAKEFUN_INPUT_DIR) and writes one integer per graph to the matching
file in /output.  Each graph has at most 40 vertices, edges may be listed
more than once, and the score is CPU time, so cheap exact reductions run
first and a bitmask branch and bound only sees the hard core that remains:

* isolated vertices never belong to a cover, and for a leaf some optimum
  cover contains its neighbour, so leaves are stripped with a queue
  (this alone solves trees, stars and paths);
* a disconnected core is solved component by component (a disjoint union
  of odd cycles is otherwise a worst case for colouring bounds);
* a sparse bipartite core is finished by Koenig's theorem through a
  maximum matching;
* everything else goes to a maximum-clique search on the complement
  graph (a minimum cover is the complement of a maximum independent
  set), pruned by a greedy colouring bound over bitmasks.  Sparse cores
  with a wide degree spread are relabelled by ascending degree first,
  which makes that colouring markedly tighter.  The colouring packs each
  vertex and its colour into one integer, so the hot loop appends once
  per vertex instead of twice.

Standard library only, deterministic, no network.
"""

import os
import sys

BIT = [1 << i for i in range(64)]


def max_independent_set_size(n, adj, degs, seed_greedy=True):
    """Branch and bound (colouring bound) on the complement graph."""
    full = (1 << n) - 1
    comp = [full & ~adj[v] & ~BIT[v] for v in range(n)]
    # closed[v] also clears v itself, so the colouring loop needs one
    # mask operation per vertex instead of an or plus a mask.
    closed = [comp[v] | BIT[v] for v in range(n)]

    # A greedy independent set (fewest neighbours first) seeds the bound.
    # It pays off on sparse cores, where the optimum independent set is
    # large; on dense cores the colouring bound is already tight and the
    # seed is skipped.
    best = 0
    if seed_greedy:
        cand = full
        for v in sorted(range(n), key=degs.__getitem__):
            if cand >> v & 1:
                best += 1
                cand &= ~(adj[v] | BIT[v])

    def colour_sort(p, closed=closed):
        # Greedy colouring of the complement; colours are non-decreasing
        # along the returned order, so the colour packed with a vertex
        # bounds how much any clique inside the prefix ending there can
        # still grow.  Each entry packs colour << 6 | vertex.
        verts = []
        append = verts.append
        colour = 0
        while p:
            colour += 1
            base = colour << 6
            avail = p
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                append(base | v)
                p ^= lsb
                avail &= ~closed[v]
        return verts

    def expand(size, p, comp=comp, BIT=BIT):
        nonlocal best
        for code in reversed(colour_sort(p)):
            if size + (code >> 6) <= best:
                return
            v = code & 63
            new_p = p & comp[v]
            if new_p:
                expand(size + 1, new_p)
            elif size + 1 > best:
                best = size + 1
            p &= ~BIT[v]

    expand(0, full)
    return best


def relabel(adj, verts):
    """Adjacency masks of the subgraph on verts, in the given order."""
    pos = [-1] * len(adj)
    for i, v in enumerate(verts):
        pos[v] = i
    sub = []
    for v in verts:
        m = adj[v]
        nm = 0
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            j = pos[u]
            if j >= 0:
                nm |= BIT[j]
        sub.append(nm)
    return sub


def bipartite_cover_size(n, adj, degs):
    """Maximum matching size if the graph is bipartite, else None.

    By Koenig's theorem that matching size is the minimum cover size.
    Colouring starts at a highest-degree vertex so that a dense odd
    cycle is usually exposed after a handful of steps.
    """
    colour = [-1] * n
    left = []
    starts = [degs.index(max(degs))]
    starts += range(n)
    for s in starts:
        if colour[s] >= 0:
            continue
        colour[s] = 0
        stack = [s]
        while stack:
            v = stack.pop()
            cv = colour[v]
            if cv == 0:
                left.append(v)
            nb = adj[v]
            while nb:
                lsb = nb & -nb
                u = lsb.bit_length() - 1
                nb ^= lsb
                cu = colour[u]
                if cu < 0:
                    colour[u] = cv ^ 1
                    stack.append(u)
                elif cu == cv:
                    return None

    match_r = [-1] * n
    seen = [0] * n
    stamp = 0
    res = 0
    unmatched = []
    for u in left:
        nb = adj[u]
        placed = False
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            nb ^= lsb
            if match_r[v] < 0:
                match_r[v] = u
                placed = True
                res += 1
                break
        if not placed:
            unmatched.append(u)

    def augment(u, st):
        nb = adj[u]
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            nb ^= lsb
            if seen[v] == st:
                continue
            seen[v] = st
            w = match_r[v]
            if w < 0 or augment(w, st):
                match_r[v] = u
                return True
        return False

    for u in unmatched:
        stamp += 1
        if augment(u, stamp):
            res += 1
    return res


def component_of(adj, seed, allowed):
    """Bitmask of the connected component of seed inside allowed."""
    comp = seed
    frontier = seed
    while frontier:
        nxt = 0
        f = frontier
        while f:
            lsb = f & -f
            v = lsb.bit_length() - 1
            f ^= lsb
            nxt |= adj[v]
        frontier = nxt & allowed & ~comp
        comp |= frontier
    return comp


def solve_core(n, adj, degs, deg_sum, deg_min, deg_max):
    """Exact cover size of a core whose minimum degree is at least 2."""
    if n <= 2:
        return 1 if n == 2 and adj[0] else 0
    if deg_sum == n * (n - 1):
        return n - 1  # complete graph

    # Component split: expand the component of vertex 0 by bitmask BFS
    # and keep it, instead of expanding it again with the rest.
    full = (1 << n) - 1
    first = component_of(adj, BIT[0], full)
    if first != full:
        total = 0
        rest = full
        comp = first
        while rest:
            rest &= ~comp
            vs = []
            cc = comp
            while cc:
                lsb = cc & -cc
                vs.append(lsb.bit_length() - 1)
                cc ^= lsb
            if len(vs) > 1:
                vs.sort(key=degs.__getitem__)
                sub = relabel(adj, vs)
                sd = list(map(int.bit_count, sub))
                total += solve_core(len(vs), sub, sd, sum(sd),
                                    min(sd), max(sd))
            if rest:
                comp = component_of(adj, rest & -rest, rest)
        return total

    if deg_sum == 2 * n:
        return (n + 1) // 2  # a single cycle

    avg_deg = deg_sum / n
    if avg_deg <= 6.5 and n > 20:
        bip = bipartite_cover_size(n, adj, degs)
        if bip is not None:
            return bip
    if avg_deg < 10 and deg_max - deg_min >= 3 and n > 20:
        # Ascending-degree labels tighten the colouring bound a lot on
        # sparse cores whose degrees are spread out.
        order = sorted(range(n), key=degs.__getitem__)
        sub = relabel(adj, order)
        return n - max_independent_set_size(
            n, sub, list(map(int.bit_count, sub)))
    return n - max_independent_set_size(n, adj, degs,
                                        seed_greedy=avg_deg <= 9)


def solve(n, adj):
    """Exact minimum vertex cover size of one graph given by masks."""
    if n == 0:
        return 0
    degs = list(map(int.bit_count, adj))
    deg_sum = sum(degs)
    if deg_sum == 0:
        return 0
    if deg_sum == n * (n - 1):
        return n - 1
    if min(degs) > 1:
        return solve_core(n, adj, degs, deg_sum, min(degs), max(degs))

    # Leaf stripping: a leaf's neighbour can always be taken into some
    # optimum cover, and isolated vertices can always be dropped.  A
    # vertex is queued when its degree falls to one and again at zero;
    # stale queue entries are filtered by the alive/degree checks.
    alive = (1 << n) - 1
    count = 0
    deg = list(degs)
    stack = [v for v in range(n) if deg[v] <= 1]
    while stack:
        v = stack.pop()
        if not (alive >> v & 1):
            continue
        dv = deg[v]
        if dv == 0:
            alive &= ~BIT[v]
            continue
        if dv > 1:
            continue
        u = (adj[v] & alive).bit_length() - 1
        count += 1
        removed = BIT[u] | BIT[v]
        nbrs = adj[u] & alive & ~removed
        alive &= ~removed
        while nbrs:
            lsb = nbrs & -nbrs
            w = lsb.bit_length() - 1
            nbrs ^= lsb
            deg[w] -= 1
            if deg[w] <= 1:
                stack.append(w)
    if not alive:
        return count
    vs = []
    a = alive
    while a:
        lsb = a & -a
        vs.append(lsb.bit_length() - 1)
        a ^= lsb
    vs.sort(key=deg.__getitem__)
    sub = relabel(adj, vs)
    sd = list(map(int.bit_count, sub))
    return count + solve_core(len(vs), sub, sd, sum(sd), min(sd), max(sd))


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    try:
        names = os.listdir(in_dir)
    except OSError:
        names = []
    if names:
        in_path = in_dir + "/" + names[0]
        out_path = out_dir + "/" + names[0].rsplit(".", 1)[0] + ".out"
    elif len(sys.argv) > 2:
        in_path, out_path = sys.argv[1], sys.argv[2]
    else:
        return

    with open(in_path, "rb") as fh:
        data = list(map(int, fh.read().split()))
    answers = []
    append = answers.append
    i = 1
    for _ in range(data[0]):
        n, m = data[i], data[i + 1]
        i += 2
        adj = [0] * n
        end = i + 2 * m
        for u, v in zip(data[i:end:2], data[i + 1:end:2]):
            adj[u] |= BIT[v]
            adj[v] |= BIT[u]
        i = end
        append(solve(n, adj))

    with open(out_path, "w") as fh:
        fh.write("\n".join(map(str, answers)) + "\n")


if __name__ == "__main__":
    main()
