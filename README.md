# Sharp Induced Matching Bounds for C₅-Free Multigraphs

The Lean development proves the sharp induced matching bound, its equality classification and stability statements, and the connected support-degree-two bound. The main declarations are `MultiGraph.mainBound`, `MultiGraph.equality`, and `MultiGraph.connected_degree_two`.

The project uses Lean 4.33.1 and Mathlib v4.33.1. See the [theorem map and audit instructions](lean/README.md) and [recorded audit](lean/LEAN-AUDIT.txt).

## Build and audit

~~~sh
cd lean
lake update
lake exe cache get
lake build
lake env lean Audit.lean
~~~
