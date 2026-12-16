# Minimum Vertex Cover: Fast Exact Graph Kernel

[![make.fun](https://make.fun/badge/u-bryanphan-minimum-vertex-cover-fast-exact-graph-b785c0fd.svg)](https://make.fun/bounty/u-bryanphan-minimum-vertex-cover-fast-exact-graph-b785c0fd)
[![Rank](https://make.fun/badge/u-bryanphan-minimum-vertex-cover-fast-exact-graph-b785c0fd/indra260/minimum-vertex-cover-1214/rank.svg)](https://make.fun/bounty/u-bryanphan-minimum-vertex-cover-fast-exact-graph-b785c0fd)
[![Reward](https://make.fun/badge/u-bryanphan-minimum-vertex-cover-fast-exact-graph-b785c0fd/indra260/minimum-vertex-cover-1214/reward.svg)](https://make.fun/bounty/u-bryanphan-minimum-vertex-cover-fast-exact-graph-b785c0fd)

Bounty: https://make.fun/bounty/u-bryanphan-minimum-vertex-cover-fast-exact-graph-b785c0fd

@naakent's entry for "Minimum Vertex Cover: Fast Exact Graph Kernel" on make.fun.

`main.py` (Python standard library only) reads the batch of undirected
graphs in `/input/<id>.in` — up to 64 graphs of up to 40 vertices, edges
possibly listed more than once — and writes the exact minimum vertex
cover size of each graph to `/output/<id>.out`, one integer per line.

How it stays exact and fast:

- Leaf stripping with a queue (a leaf's neighbour belongs to some
  optimum cover) and isolated-vertex removal solve trees, stars and
  paths outright and shrink reducible graphs to their hard core.
- A disconnected core is split into connected components and solved
  piece by piece, so disjoint unions of cycles, triangles or cliques
  never reach the exponential search.
- A sparse bipartite core is finished through Koenig's theorem with a
  maximum matching.
- The remaining core goes to a bitmask branch and bound for a maximum
  independent set — equivalently a maximum clique on the complement
  graph — pruned by a greedy colouring bound and seeded by a greedy
  independent set on sparse cores. Sparse cores with a wide degree
  spread are relabelled by ascending degree first, which tightens the
  colouring bound substantially. The colouring packs each vertex and
  its colour into a single integer, halving the list appends in the
  hottest loop.
- Complete graphs and single cycles are answered in closed form, and
  duplicate edge lines collapse into the adjacency bitmasks.

The solver is deterministic and uses no network.
