/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
import Lake
open Lake DSL

package Li2Lean where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "25e572b8074098af3f09d4cb2a4231cbdc584534"

@[default_target]
lean_lib Li2Lean where
  roots := #[`Li2Lean.AllN.Producers, `Challenge, `Solution, `SolutionAxioms]
  globs := #[.submodules `Li2Lean, .one `Challenge, .one `Solution, .one `SolutionAxioms]
