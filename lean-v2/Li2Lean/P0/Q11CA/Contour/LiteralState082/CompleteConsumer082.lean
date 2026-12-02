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

/-!
Exact symbolic consumers for our original v13 contour checker.

SOURCE_ONLY_UNCOMPILED. No new numeric data or replacement checker is
introduced. Equality witnesses are ordinary opaque theorems, not aliases.
The edge provider owns q11WDIFrom/q11WIFrom/atanI receipt construction.
-/

/-- Optional split of the original Taylor arithmetic on literal inputs.
The original coefficient 1100 and the original two squared endpoints remain.
This lemma never evaluates the Fourier, edge, log, or atan producers. -/
theorem q11CellLowerReceipts082_exact (W D T : QI) (c : Cell)
    (P : QI) (R L : Rat)
    (hprod : mul D ⟨PI.lo * c.lo - T.hi, PI.hi * c.hi - T.lo⟩ = P)
    (hmax : max ((PI.lo * c.lo - T.hi) ^ 2)
      ((PI.hi * c.hi - T.lo) ^ 2) = R)
    (hlower : W.lo + P.lo - 1100 * R = L) :
    cellLower W D T c = L := by
  unfold cellLower
  rw [hprod, hmax]
  exact hlower

/-- BOTH endpoint branches are supplied, even when an individual cell's
branch is inactive. Each hypothesis is checked on literal inputs separately.
All four original main guards are retained without weakening. -/
theorem q11CheckCellFromReceipts082_exact
    (b : Nat → QI) (W D T W0 Wpi : QI) (c : Cell)
    (h0 : q11WIFrom b 1 0 = W0)
    (hpi : q11WIFrom b (-1) 0 = Wpi)
    (hmain : decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 1 ∧
      c.lower ≤ cellLower W D T c) = true)
    (hleft : (if c.lo = 0 then decide (c.lower ≤ W0.lo) else true) = true)
    (hright : (if c.hi = 1 then decide (c.lower ≤ Wpi.lo) else true) = true) :
    q11CheckCellFrom b W D T c = true := by
  unfold q11CheckCellFrom
  rw [h0, hpi]
  simp only [Bool.and_eq_true]
  exact ⟨⟨hmain, hleft⟩, hright⟩

/-- Main-guard adapter when cellLower itself has an exact literal receipt. -/
theorem q11CheckCellFromLowerReceipt082_exact
    (b : Nat → QI) (W D T W0 Wpi : QI) (c : Cell) (L : Rat)
    (h0 : q11WIFrom b 1 0 = W0)
    (hpi : q11WIFrom b (-1) 0 = Wpi)
    (hlower : cellLower W D T c = L)
    (hmain : decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 1 ∧ c.lower ≤ L) = true)
    (hleft : (if c.lo = 0 then decide (c.lower ≤ W0.lo) else true) = true)
    (hright : (if c.hi = 1 then decide (c.lower ≤ Wpi.lo) else true) = true) :
    q11CheckCellFrom b W D T c = true := by
  apply q11CheckCellFromReceipts082_exact b W D T W0 Wpi c h0 hpi
  · rw [hlower]
    exact hmain
  · exact hleft
  · exact hright

theorem q11AllCellsFromNil082_exact (b : Nat → QI) (W D T : QI) :
    q11AllCellsFrom b W D T [] = true := rfl

/-- A separate opaque cell theorem is consumed once; no whole-cell-stream
decision occurs here. The tail must be exactly the next ordered tail. -/
theorem q11AllCellsFromCons082_exact
    (b : Nat → QI) (W D T : QI) (c : Cell) (cs : List Cell)
    (hcell : q11CheckCellFrom b W D T c = true)
    (htail : q11AllCellsFrom b W D T cs = true) :
    q11AllCellsFrom b W D T (c :: cs) = true := by
  change (q11CheckCellFrom b W D T c && q11AllCellsFrom b W D T cs) = true
  simp only [Bool.and_eq_true]
  exact ⟨hcell, htail⟩

theorem q11AllCellsFromStream082_exact
    (b : Nat → QI) (W D T : QI) (cs : List Cell)
    (h : ∀ c ∈ cs, q11CheckCellFrom b W D T c = true) :
    q11AllCellsFrom b W D T cs = true := by
  induction cs with
  | nil => exact q11AllCellsFromNil082_exact b W D T
  | cons c cs ih =>
      apply q11AllCellsFromCons082_exact b W D T c cs
      · exact h c (List.mem_cons.mpr (Or.inl rfl))
      · exact ih (fun d hd => h d (List.mem_cons_of_mem c hd))

/-- Exact t/c/s and WDI/T witnesses bind literal evaluations to the ORIGINAL
group. In particular, a hint t is never substituted for g.t without proof. -/
theorem q11CheckGrpFromReceipts082_exact
    (b : Nat → QI) (g : Grp) (c s : Rat) (W D T : QI)
    (hc : ContourKit.weierstrassCos g.t = c)
    (hs : ContourKit.weierstrassSin g.t = s)
    (hwd : q11WDIFrom b c s = (W, D))
    (hT : smul 2 (atanI g.t) = T)
    (ht : decide (0 < g.t) = true)
    (hcells : q11AllCellsFrom b W D T g.cells = true) :
    q11CheckGrpFrom b g = true := by
  unfold q11CheckGrpFrom
  rw [hc, hs, hwd, hT]
  simp only [Bool.and_eq_true]
  exact ⟨ht, hcells⟩

/-- Adapter for an exact t and cell-stream binding, such as group000's
separately checked identity to the original shard literal. -/
theorem q11CheckGrpFromLiteral082_exact
    (b : Nat → QI) (g : Grp) (t c s : Rat) (cs : List Cell) (W D T : QI)
    (hgt : g.t = t) (hgcs : g.cells = cs)
    (hc : ContourKit.weierstrassCos t = c)
    (hs : ContourKit.weierstrassSin t = s)
    (hwd : q11WDIFrom b c s = (W, D))
    (hT : smul 2 (atanI t) = T)
    (ht : decide (0 < t) = true)
    (hcells : q11AllCellsFrom b W D T cs = true) :
    q11CheckGrpFrom b g = true := by
  apply q11CheckGrpFromReceipts082_exact b g c s W D T
  · rw [hgt]
    exact hc
  · rw [hgt]
    exact hs
  · exact hwd
  · rw [hgt]
    exact hT
  · rw [hgt]
    exact ht
  · rw [hgcs]
    exact hcells

theorem q11AllGrpFromNil082_exact (b : Nat → QI) :
    q11AllGrpFrom b [] = true := rfl

theorem q11AllGrpFromCons082_exact
    (b : Nat → QI) (g : Grp) (gs : List Grp)
    (hgroup : q11CheckGrpFrom b g = true)
    (htail : q11AllGrpFrom b gs = true) :
    q11AllGrpFrom b (g :: gs) = true := by
  change (q11CheckGrpFrom b g && q11AllGrpFrom b gs) = true
  simp only [Bool.and_eq_true]
  exact ⟨hgroup, htail⟩

theorem q11AllGrpFromStream082_exact (b : Nat → QI) (gs : List Grp)
    (h : ∀ g ∈ gs, q11CheckGrpFrom b g = true) :
    q11AllGrpFrom b gs = true := by
  induction gs with
  | nil => exact q11AllGrpFromNil082_exact b
  | cons g gs ih =>
      apply q11AllGrpFromCons082_exact b g gs
      · exact h g (List.mem_cons.mpr (Or.inl rfl))
      · exact ih (fun d hd => h d (List.mem_cons_of_mem g hd))

/-- Original append bridge, with no decision of the combined group stream. -/
theorem q11AllGrpFromAppend082_exact (b : Nat → QI) (xs ys : List Grp)
    (hx : q11AllGrpFrom b xs = true)
    (hy : q11AllGrpFrom b ys = true) :
    q11AllGrpFrom b (xs ++ ys) = true := by
  rw [q11AllGrpFrom_append]
  simp only [Bool.and_eq_true]
  exact ⟨hx, hy⟩

/-- The unchanged shard/root theorem is recovered only after exact ordered
stream identity. Floor, chain, coverage, BTab and gamma remain separate
original consumers; none follows just from this Boolean theorem. -/
theorem q11AllGrpFromOriginal082_exact
    (b : Nat → QI) (original literal : List Grp)
    (hstream : original = literal)
    (hcheck : q11AllGrpFrom b literal = true) :
    q11AllGrpFrom b original = true := by
  rw [hstream]
  exact hcheck

end Li2Lean.P0.Q11Data
end
