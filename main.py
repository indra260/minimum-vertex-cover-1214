"""Exact minimum vertex cover sizes for a batch of small undirected graphs.

Reads the single batch file in /input and writes one integer per graph to
the matching file in /output.  Each graph has at most 40 vertices, edges
may be listed more than once, and the score is CPU time, so the solver is
built around cheap exact reductions first and a bitmask branch and bound
only for the hard core that remains:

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
  which makes that colouring markedly tighter.

Standard library only, deterministic, no network.
"""

import os
import sys

sys.setrecursionlimit(10000)

BIT = [1 << i for i in range(64)]


def max_independent_set_size(n, adj, seed_greedy=True):
    """Branch and bound (colouring bound) on the complement graph."""
    full = (1 << n) - 1
    comp = [full & ~adj[v] & ~(1 << v) for v in range(n)]

    # A greedy independent set (fewest neighbours first) seeds the bound.
    # It pays off on sparse cores, where the optimum independent set is
    # large; on dense cores the colouring bound is already tight and the
    # seed is skipped.
    best = [0]
    if seed_greedy:
        cand = full
        for v in sorted(range(n), key=lambda v: adj[v].bit_count()):
            if cand >> v & 1:
                best[0] += 1
                cand &= ~(adj[v] | (1 << v))

    def colour_sort(p):
        # Greedy colouring of the complement; colours are non-decreasing
        # along the returned vertex order, so colour[i] bounds how much
        # any clique inside the first i+1 vertices can still grow.
        verts = []
        colours = []
        colour = 0
        while p:
            colour += 1
            avail = p
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                verts.append(v)
                colours.append(colour)
                p &= ~lsb
                avail &= ~lsb
                avail &= ~comp[v]
        return verts, colours

    def expand(size, p):
        verts, colours = colour_sort(p)
        for i in range(len(verts) - 1, -1, -1):
            if size + colours[i] <= best[0]:
                return
            v = verts[i]
            new_p = p & comp[v]
            if new_p:
                expand(size + 1, new_p)
            elif size + 1 > best[0]:
                best[0] = size + 1
            p &= ~(1 << v)

    expand(0, full)
    return best[0]


def relabel(adj, verts):
    """Adjacency masks of the subgraph on verts, in the given order."""
    pos = {}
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
            j = pos.get(u)
            if j is not None:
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
    starts = [degs.index(max(degs))] + list(range(n))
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


def solve_core(n, adj, degs, deg_sum, deg_min, deg_max):
    """Exact cover size of a core whose minimum degree is at least 2."""
    if n <= 2:
        return 1 if n == 2 and adj[0] else 0
    if deg_sum == n * (n - 1):
        return n - 1  # complete graph

    # Component split: expand the component of vertex 0 by bitmask BFS.
    full = (1 << n) - 1
    comp = BIT[0] | adj[0]
    frontier = adj[0]
    while frontier:
        nxt = 0
        f = frontier
        while f:
            lsb = f & -f
            v = lsb.bit_length() - 1
            f ^= lsb
            nxt |= adj[v]
        frontier = nxt & ~comp
        comp |= frontier
    if comp != full:
        total = 0
        rest = full
        while rest:
            seed = rest & -rest
            c = seed
            fr = seed
            while fr:
                nxt = 0
                f = fr
                while f:
                    lsb = f & -f
                    v = lsb.bit_length() - 1
                    f ^= lsb
                    nxt |= adj[v]
                fr = nxt & rest & ~c
                c |= fr
            rest &= ~c
            vs = []
            cc = c
            while cc:
                lsb = cc & -cc
                vs.append(lsb.bit_length() - 1)
                cc ^= lsb
            if len(vs) == 1:
                continue
            vs.sort(key=lambda v: degs[v])
            sub = relabel(adj, vs)
            sd = [x.bit_count() for x in sub]
            total += solve_core(len(vs), sub, sd, sum(sd), min(sd), max(sd))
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
        order = sorted(range(n), key=lambda v: degs[v])
        return n - max_independent_set_size(n, relabel(adj, order))
    return n - max_independent_set_size(n, adj, seed_greedy=avg_deg <= 9)


def solve(n, adj):
    """Exact minimum vertex cover size of one graph given by masks."""
    if n == 0:
        return 0
    degs = [a.bit_count() for a in adj]
    deg_sum = sum(degs)
    if deg_sum == 0:
        return 0
    if deg_sum == n * (n - 1):
        return n - 1
    deg_min = min(degs)
    if deg_min > 1:
        return solve_core(n, adj, degs, deg_sum, deg_min, max(degs))

    # Leaf stripping: a leaf's neighbour can always be taken into some
    # optimum cover, and isolated vertices can always be dropped.
    alive = (1 << n) - 1
    count = 0
    deg = list(degs)
    stack = [v for v in range(n) if deg[v] <= 1]
    queued = [deg[v] <= 1 for v in range(n)]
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
            if deg[w] <= 1 and not queued[w]:
                queued[w] = True
                stack.append(w)
    if not alive:
        return count
    vs = []
    a = alive
    while a:
        lsb = a & -a
        vs.append(lsb.bit_length() - 1)
        a ^= lsb
    vs.sort(key=lambda v: deg[v])
    sub = relabel(adj, vs)
    sd = [x.bit_count() for x in sub]
    return count + solve_core(len(vs), sub, sd, sum(sd), min(sd), max(sd))


def main():
    try:
        names = os.listdir("/input")
    except OSError:
        names = []
    if names:
        in_path = "/input/" + names[0]
        out_path = "/output/" + names[0].rsplit(".", 1)[0] + ".out"
    elif len(sys.argv) > 2:
        in_path, out_path = sys.argv[1], sys.argv[2]
    else:
        return

    with open(in_path, "rb") as fh:
        data = list(map(int, fh.read().split()))
    answers = []
    i = 1
    for _ in range(data[0]):
        n, m = data[i], data[i + 1]
        i += 2
        adj = [0] * n
        end = i + 2 * m
        while i < end:
            u = data[i]
            v = data[i + 1]
            i += 2
            adj[u] |= BIT[v]
            adj[v] |= BIT[u]
        answers.append(solve(n, adj))

    with open(out_path, "w") as fh:
        fh.write("\n".join(map(str, answers)) + "\n")


if __name__ == "__main__":
    main()
