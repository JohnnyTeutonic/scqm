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

## Quick build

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

## Debian / WSL2 test workflow

This repository is intended to be tested from a Linux filesystem, especially under Debian or WSL2, rather than directly from `/mnt/c`.

### Debian

```bash
git clone https://github.com/JohnnyTeutonic/scqm.git
cd scqm
lake build quantum_memory.FractalReviewerEntry
```

### WSL2

Copy the repository into your Linux home directory, then build there:

```bash
cp -r /mnt/c/Users/jonat/OneDrive/Documents/scqm ~/scqm
cd ~/scqm
lake build quantum_memory.FractalReviewerEntry
```

If you want to build the full extracted package in WSL2:

```bash
cd ~/scqm
lake build QuantumMemory
```

## Notes

- `FractalReviewerEntry` is the recommended lightweight entry point for reviewer-facing builds.
- Some other `quantum_memory` files are substantially heavier than the reviewer entry.
- The copied `SelfCorrectingQMConsolidated.lean` header points back to this repository and to this README for build instructions.