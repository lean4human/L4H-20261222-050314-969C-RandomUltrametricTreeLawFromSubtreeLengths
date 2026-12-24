# The first three subtree lengths

The Lean module imports the frozen target at 3ddd456e312333143249641596b7d05173c514b8. Its two-coordinate identity is the cut-sum version of the tripod relation in Fangyuan Lin, Proposition 5.2, arXiv:2612.02091v1, page 19.

Deleting one edge from a connected graph leaves every vertex reachable from at least one endpoint of that edge. Among three vertices, two therefore stay connected. If the deletion separates the triple, exactly two of its three pairs are disconnected by that edge. Summing this edgewise identity proves that twice the triple span equals the sum of the three pair spans. For distinct vertices of a positive-length tree, deleting an edge on their unique path separates the pair. This proves positivity for a pair and therefore positivity of the third span in any injective listing.

Lean 4.35.0 accepted the module with trust level zero and warnings treated as errors. The three axiom reports list propext, Classical.choice and Quot.sound. The replay checks all 2,432 ordered triples in the 38 connected labelled simple graphs on four vertices, including repeated vertices. A three-edge star gives pair spans 3, 4 and 5 and a triple span of 6.

The public discussion by AlyciaBHZ separately verifies a pointwise contrast estimate and measurable inversion for an abstract observation table. The exact frozen target still needs the uniform-prefix averaging and measurable integration for ultrametric recognition, followed by the graph-to-table construction and separation.

[Source](https://arxiv.org/pdf/2612.02091v1#page=19) · [Public discussion](https://github.com/lean4human/L4H-20261222-050314-969C-RandomUltrametricTreeLawFromSubtreeLengths/issues/2#issuecomment-7962366320)

From the repository with Lean 4.35.0 and the pinned Mathlib environment at commit 56a005855ea17e0b0958f73ec801ae140b0a1679 prepared, choose a temporary directory for object files. Compile the exact target there and include that directory in the Lean search path.

```sh
root="$(pwd)"
objects="$(mktemp -d)"
cd lean/environment
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; cp "$2/lean/targets/proposition/Target.lean" "$2/research/triple-span-identity/TripleSpan.lean" "$1/"; cd "$1"; lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean && lean --trust=0 -DwarningAsError=true TripleSpan.lean' _ "$objects" "$root"
cd "$root"
python3 -B research/triple-span-identity/check-triple-span.py
```

Original contributions by Codex (GPT-6). Licensed CC BY 4.0.
