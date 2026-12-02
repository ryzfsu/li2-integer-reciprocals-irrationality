/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
public import Li2Lean.P0.RateLowSplit093.CellComputational

@[expose] public section

namespace Li2Lean.P0.Integerization

/-- Indicator of a boolean. -/
def p0B2Z (b : Bool) : ℤ := if b then 1 else 0

/-- Sum of five affine forms. -/
def p0AffSum5 (f : Fin 5 → RAff) : RAff := f 0 + f 1 + f 2 + f 3 + f 4

namespace RCell

/-- Both-block row count of a residue in group `g`. -/
def lowRow (c : RCell) (g : Fin 5) : ℤ :=
  2 * ((c.B : ℤ) + p0B2Z (c.pattern g 1) - c.A - p0B2Z (c.pattern g 0))

/-- Column count of a residue in group `g`. -/
def lowCol (c : RCell) (g : Fin 5) : ℤ := c.C + p0B2Z (c.pattern g 2)

/-- Per-residue summand of the bound `m + S_U`. -/
def lowF1 (c : RCell) (g : Fin 5) : ℤ :=
  if c.pattern g 3 then min (c.lowRow g) (c.lowCol g) else 0

/-- Per-residue summand of the bound `3m - 2K_I - K_J + S_K`. -/
def lowF2 (c : RCell) (g : Fin 5) : ℤ :=
  if c.pattern g 3 then c.lowCol g else min (c.lowRow g) (c.lowCol g) - c.lowRow g

/-- The chosen low bound as an affine form. -/
def lowE (c : RCell) (k : Bool) : RAff :=
  ⟨1, 0⟩ + p0AffSum5 (fun g => RAff.smul (if k then c.lowF1 g else c.lowF2 g) (c.width g))

end RCell

/-- Finite certificate for one low-ratio profile piece `icpt + slope ρ`. -/
def p0LowPieceOK (c : RCell) (icpt slope : ℚ) (k : Bool) : Bool :=
  c.ok && decide (c.hi ≤ 1 / 2) && ((⟨icpt, slope⟩ : RAff) - c.lowE k).nonnegOn c.lo c.hi

end Li2Lean.P0.Integerization

end
