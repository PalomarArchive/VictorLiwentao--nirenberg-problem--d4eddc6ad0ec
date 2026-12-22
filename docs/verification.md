# Verifying the Lean proof

[Paper-to-Lean guide](259.md) · [Checkpoint statements](../Challenge.lean) · [Proofs](../Solution.lean) · [Formalization record](../formalization.yaml)

The proof quantifies over smooth functions on the unit two-sphere, in two stereographic charts. It relates existence of a conformal metric to strict positivity of a spectral limit. The finite examples check spherical integrals used in the matrices.

## Build and replay

Use Linux with [elan](https://github.com/leanprover/elan), Git, Python 3, Bash and bubblewrap. Lake’s comparator requires permission to create a sandbox. Run from the repository root.

```sh
lake exe cache get
./verification/verify.sh
lake env leanchecker --verbose Challenge
```

For compilation alone, run `lake build`. The [toolchain](../lean-toolchain) selects Lean 4.35.0. The [manifest](../lake-manifest.json) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all eight other dependencies. The cache command downloads prebuilt dependencies. This project builds its own proof modules from source.

| Step in [verify.sh](../verification/verify.sh) | What it checks |
| --- | --- |
| [Build and coverage](../verification/check_project.py) | Lake builds both entry points. The script checks all nine dependency revisions, tracked changes and inclusion of all 131 modules in [ProofAtlas.lean](../ProofAtlas.lean). |
| [Examples](../verification/Examples.lean) | Lean evaluates concrete finite cases. |
| [Axiom audit](../verification/Audit.lean) | Each entry point is loaded separately. Lean prints dependencies for 36 named results and checks all declarations defined by the imported project modules, including private declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |
| [Lake comparator](../verification/compare.sh) | The [configuration](../comparator.json) specifies 36 theorem targets and 30 definitions. The comparator checks the exported terms against the fixed statements. |
| Fresh replay | `lake env leanchecker --fresh Solution` replays the solution and its imports starting from an empty kernel environment. |

The separate command for `Challenge` replays its declarations against their imports. Both entry points expose `ProofAtlas.Checkpoints.nirenbergProblem`. They share definitions and supporting proofs. The [paper-to-Lean guide](259.md) explains the mathematical meaning of those definitions.

## Source history

The 131 files in [ProofAtlas/Nirenberg](../ProofAtlas/Nirenberg/) are copied unchanged from [the shared Lean development](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/4d6b603af1311d59b90d7179bacdc96087a5352c/lean/ProofAtlas/Nirenberg). The imports, checkpoints, example files, documentation and verification configuration are restricted to this paper. The namespace is preserved so that the same declaration names work in both trees. A checkout of the shared project is unnecessary.

## Check the paper files

With Python 3.12 with [SymPy 1.14.0](../requirements.txt), run `./verification/check_sources.sh` to validate the [file manifest](../SHA256SUMS) and compare the Python output with the recorded calculations. See the [manuscript notes](../verification.md) for details.
