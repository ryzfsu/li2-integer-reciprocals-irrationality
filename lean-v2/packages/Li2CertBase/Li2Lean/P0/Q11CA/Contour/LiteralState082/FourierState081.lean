/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.Q11GammaContourCertificate

@[expose] public section

namespace Li2Lean.P0.Q11Data

open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI

/- Our original q11FstateFrom recurrence, exposed as one literal-state step.
   SOURCE ONLY: this helper has not been elaborated or kernel checked. -/
noncomputable def q11FourierStep081 (b : Nat → QI) (c s : Rat) (n : Nat) (t : FS) : FS :=
  ⟨t.c1, 2 * c * t.c1 - t.c0, t.s1, 2 * c * t.s1 - t.s0,
    rnd (add t.v (smul t.c1 (b n))),
    rnd (add t.d (smul ((n + 1 : Rat) * t.s1) (b n)))⟩

/- Field equality avoids assuming that FS or QI has DecidableEq. -/
def q11FSFields081 (a b : FS) : Prop :=
  a.c0 = b.c0 ∧ a.c1 = b.c1 ∧ a.s0 = b.s0 ∧ a.s1 = b.s1 ∧
  a.v.lo = b.v.lo ∧ a.v.hi = b.v.hi ∧
  a.d.lo = b.d.lo ∧ a.d.hi = b.d.hi

theorem q11FSFields081_sound {a b : FS} (h : q11FSFields081 a b) : a = b := by
  cases a with
  | mk a0 a1 a2 a3 av ad =>
    cases b with
    | mk b0 b1 b2 b3 bv bd =>
      cases av
      cases ad
      cases bv
      cases bd
      simp_all [q11FSFields081]

theorem q11FourierSeed081_exact (b : Nat → QI) (c s : Rat) (u : FS)
    (h : q11FSFields081 ⟨1, c, 0, s, pt 0, pt 0⟩ u) :
    q11FstateFrom b c s 0 = u :=
  q11FSFields081_sound h

theorem q11FourierNext081_exact (b : Nat → QI) (c s : Rat) (n : Nat)
    (t u : FS) (hprev : q11FstateFrom b c s n = t)
    (hstep : q11FSFields081 (q11FourierStep081 b c s n t) u) :
    q11FstateFrom b c s (n + 1) = u := by
  change q11FourierStep081 b c s n (q11FstateFrom b c s n) = u
  rw [hprev]
  exact q11FSFields081_sound hstep

end Li2Lean.P0.Q11Data

end
