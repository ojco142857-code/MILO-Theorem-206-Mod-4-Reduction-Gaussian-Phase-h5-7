import Lake
open Lake DSL

package «Teorema206Phase7» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema206Phase7» where
  roots := #[`Teorema206Phase7, `Teorema206Phase7Verificado]
