import Lake
open Lake DSL

package «scqm» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "f79622f2755d1326b5a1eff9917f5c663c4b8849"

@[default_target]
lean_lib «QuantumMemory» where
  globs := #[.submodules `quantum_memory]
