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
public import Mathlib

@[expose] public section

namespace Li2Lean.P0.Integerization

/-- The affine form `c0 * m + c1 * p`. -/
structure RAff where
  c0 : ℚ
  c1 : ℚ
  deriving DecidableEq

namespace RAff

/-- Value at the ratio `ρ = p / m`, normalized by `m`. -/
def ev (L : RAff) (ρ : ℚ) : ℚ := L.c0 + L.c1 * ρ

/-- Value at `(m, p)`. -/
def val (L : RAff) (m p : ℚ) : ℚ := L.c0 * m + L.c1 * p

instance : Add RAff := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Sub RAff := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
instance : Zero RAff := ⟨⟨0, 0⟩⟩

/-- Scalar multiple. -/
def smul (z : ℚ) (a : RAff) : RAff := ⟨z * a.c0, z * a.c1⟩

/-- Nonnegative at both interval endpoints. -/
def nonnegOn (L : RAff) (lo hi : ℚ) : Bool :=
  decide (0 ≤ L.ev lo) && decide (0 ≤ L.ev hi)

/-- Nonnegative at both endpoints and positive at one of them. -/
def posOpen (L : RAff) (lo hi : ℚ) : Bool :=
  L.nonnegOn lo hi && (decide (0 < L.ev lo) || decide (0 < L.ev hi))


end RAff

/-- The four affine thresholds `α, β, γ, τ` for the floors `A, B, C, Q`. -/
def p0ThrAff (A B C Q : ℕ) : Fin 4 → RAff :=
  ![⟨1 / 4, -(A : ℚ)⟩, ⟨5 / 4, -(B : ℚ)⟩, ⟨2, -(C : ℚ)⟩, ⟨-1 / 2, (Q : ℚ) + 1⟩]

/-- The actual integer thresholds. -/
def p0Thr (m p : ℕ) : Fin 4 → ℕ :=
  ![(m / 4) % p, (m / 4 + m) % p, (2 * m) % p, p - (m / 2) % p]

/-- A certified residue cell: an interval, its floors, and the sorted order of
its thresholds (`perm j` is the threshold in sorted position `j`). -/
structure RCell where
  lo : ℚ
  hi : ℚ
  A : ℕ
  B : ℕ
  C : ℕ
  Q : ℕ
  perm : Fin 4 → Fin 4
  deriving DecidableEq

namespace RCell

/-- Sorted cut points `0 = S₀ ≤ S₁ ≤ … ≤ S₄ ≤ S₅ = p`. -/
def S (c : RCell) : Fin 6 → RAff :=
  ![0, p0ThrAff c.A c.B c.C c.Q (c.perm 0), p0ThrAff c.A c.B c.C c.Q (c.perm 1),
    p0ThrAff c.A c.B c.C c.Q (c.perm 2), p0ThrAff c.A c.B c.C c.Q (c.perm 3), ⟨0, 1⟩]

/-- Width of residue group `g`. -/
def width (c : RCell) (g : Fin 5) : RAff := c.S g.succ - c.S g.castSucc

/-- Bit pattern of group `g`: threshold `k` lies above the group. -/
def pattern (c : RCell) (g : Fin 5) (k : Fin 4) : Bool :=
  decide (∃ j : Fin 4, g.val ≤ j.val ∧ c.perm j = k)

/-- Rational certificate for the floors and the threshold order. -/
def ok (c : RCell) : Bool :=
  decide (0 < c.lo) && decide (c.lo < c.hi) &&
  (⟨1 / 4, -(c.A : ℚ)⟩ : RAff).nonnegOn c.lo c.hi &&
  (⟨-(1 / 4), (c.A : ℚ) + 1⟩ : RAff).posOpen c.lo c.hi &&
  (⟨5 / 4, -(c.B : ℚ)⟩ : RAff).nonnegOn c.lo c.hi &&
  (⟨-(5 / 4), (c.B : ℚ) + 1⟩ : RAff).posOpen c.lo c.hi &&
  (⟨2, -(c.C : ℚ)⟩ : RAff).nonnegOn c.lo c.hi &&
  (⟨-2, (c.C : ℚ) + 1⟩ : RAff).posOpen c.lo c.hi &&
  (⟨1 / 2, -(c.Q : ℚ)⟩ : RAff).nonnegOn c.lo c.hi &&
  (⟨-(1 / 2), (c.Q : ℚ) + 1⟩ : RAff).posOpen c.lo c.hi &&
  decide (∀ k : Fin 4, ∃ j : Fin 4, c.perm j = k) &&
  decide (∀ a b : Fin 6, a ≤ b → (c.S b - c.S a).nonnegOn c.lo c.hi = true)

end RCell

/-- Actual sorted cut points. -/
def p0CutAct (c : RCell) (m p : ℕ) : Fin 6 → ℕ :=
  ![0, p0Thr m p (c.perm 0), p0Thr m p (c.perm 1), p0Thr m p (c.perm 2),
    p0Thr m p (c.perm 3), p]


end Li2Lean.P0.Integerization

end
