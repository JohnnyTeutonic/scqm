# scqm

Standalone Lean 4 package for the self-correcting quantum memory (SCQM) formalization.

## Repository

Intended GitHub repository:

`https://github.com/JohnnyTeutonic/scqm`

The main SCQM source file is:

- `quantum_memory/SelfCorrectingQMConsolidated.lean`

The lightweight reviewer-facing target is:

- `quantum_memory.FractalReviewerEntry`

## Requirements

- Lean toolchain: `leanprover/lean4:v4.27.0-rc1`
- `lake`
- network access on first build so Lake can fetch `mathlib4`

## Build

From the repository root:

```bash
lake build quantum_memory.FractalReviewerEntry
```

You can also build the main SCQM file directly:

```bash
lake build quantum_memory.SelfCorrectingQMConsolidated
```

To build all modules in this extracted package:

```bash
lake build QuantumMemory
```

## Notes

- `FractalReviewerEntry` is the recommended lightweight entry point for reviewer-facing builds.
- Some other `quantum_memory` files are substantially heavier than the reviewer entry.
- The copied `SelfCorrectingQMConsolidated.lean` header points back to this repository and to this README for build instructions.
