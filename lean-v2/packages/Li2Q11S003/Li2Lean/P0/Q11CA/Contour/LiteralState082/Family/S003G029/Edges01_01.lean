/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G029.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G029082P01U : Rat := ((5034522748869814140527 : Rat) / 2583734293850315802500)
def q11EdgeS003G029082P01LogArgument : Rat := ((26444196834838772408512702055452723703837729 : Rat) / 6675682901218190047321167228981219006250000)
def q11EdgeS003G029082P01AtanArgument : Rat := ((5034522748869814140527 : Rat) / 1047748789525000000000)
theorem q11EdgeS003G029082P01U_exact : q11EdgeS003G029082X - pinnedEdge 1 = q11EdgeS003G029082P01U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (12 : Int) * 5167468587700631605000) * (2583734293850315802500 : Int) = (5034522748869814140527 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 1) = N3.frac (5034522748869814140527) (2583734293850315802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P01U = N3.frac (5034522748869814140527) (2583734293850315802500) := rfl
  have hInt9 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5034522748869814140527 : Int) * 2583734293850315802500 = (5034522748869814140527 : Int) * 2583734293850315802500 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 1) = q11EdgeS003G029082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P01LogArgument_exact : q11EdgeS003G029082P01U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P01LogArgument := by
  have hBridge1 : q11EdgeS003G029082P01U = N3.frac (5034522748869814140527) (2583734293850315802500) := rfl
  have hInt2 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034522748869814140527 : Int) * (5034522748869814140527 : Int) * (6675682901218190047321167228981219006250000 : Int) = (25346419308887669658787077055452723703837729 : Int) * 2583734293850315802500 * 2583734293850315802500 := rfl
  have hBridge6 : (q11EdgeS003G029082P01U * q11EdgeS003G029082P01U) = N3.frac (25346419308887669658787077055452723703837729) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01U ^ 2) = (q11EdgeS003G029082P01U * q11EdgeS003G029082P01U) := pow_two q11EdgeS003G029082P01U
  have hBridge8 : (q11EdgeS003G029082P01U ^ 2) = N3.frac (25346419308887669658787077055452723703837729) (6675682901218190047321167228981219006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt10 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419099515810000000 : Int) * (419099515810000000 : Int) * (1068109264194910407571386756636995041 : Int) = (175644404152176439956100000000000000 : Int) * 1033493717540126321 * 1033493717540126321 := rfl
  have hBridge14 : (q11EdgeS003G029082Y * q11EdgeS003G029082Y) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G029082Y ^ 2) = (q11EdgeS003G029082Y * q11EdgeS003G029082Y) := pow_two q11EdgeS003G029082Y
  have hBridge16 : (q11EdgeS003G029082Y ^ 2) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := hBridge15.trans hBridge14
  have hInt17 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25346419308887669658787077055452723703837729 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 6675682901218190047321167228981219006250000) * (6675682901218190047321167228981219006250000 : Int) = (26444196834838772408512702055452723703837729 : Int) * 6675682901218190047321167228981219006250000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P01U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (26444196834838772408512702055452723703837729) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P01LogArgument = N3.frac (26444196834838772408512702055452723703837729) (6675682901218190047321167228981219006250000) := rfl
  have hInt23 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26444196834838772408512702055452723703837729 : Int) * 6675682901218190047321167228981219006250000 = (26444196834838772408512702055452723703837729 : Int) * 6675682901218190047321167228981219006250000 := rfl
  have hBridge26 : ((q11EdgeS003G029082P01U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P01AtanArgument_exact : q11EdgeS003G029082P01U / q11EdgeS003G029082Y = q11EdgeS003G029082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P01U = N3.frac (5034522748869814140527) (2583734293850315802500) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5034522748869814140527 : Int) * 1033493717540126321 * (1047748789525000000000 : Int) = (5034522748869814140527 : Int) * 2583734293850315802500 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P01U / q11EdgeS003G029082Y) = N3.frac (5034522748869814140527) (1047748789525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P01AtanArgument = N3.frac (5034522748869814140527) (1047748789525000000000) := rfl
  have hInt10 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5034522748869814140527 : Int) * 1047748789525000000000 = (5034522748869814140527 : Int) * 1047748789525000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P01U / q11EdgeS003G029082Y) = q11EdgeS003G029082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P01LogK : Int := 2
def q11EdgeS003G029082P01LogDown : Rat := ((1088866200557 : Rat) / 1099511627776)
def q11EdgeS003G029082P01LogUp : Rat := ((544433100279 : Rat) / 549755813888)
def q11EdgeS003G029082P01LogY : Rat := ((-10645427219 : Rat) / 2188377828333)
theorem q11EdgeS003G029082P01LogK_exact : logRed q11EdgeS003G029082P01LogArgument = q11EdgeS003G029082P01LogK := by
  have hBridge1 : q11EdgeS003G029082P01LogArgument = N3.frac (26444196834838772408512702055452723703837729) (6675682901218190047321167228981219006250000) := rfl
  have hInt2 : (6675682901218190047321167228981219006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2624386194794001399102570946602754121767631 : Int) * 26444196834838772408512702055452723703837729 + (10395907974164247703080831210440572809678539 : Int) * 6675682901218190047321167228981219006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P01LogArgument.num = (26444196834838772408512702055452723703837729 : Int) ∧ q11EdgeS003G029082P01LogArgument.den = (6675682901218190047321167228981219006250000 : Nat) := N3.canonical hInt2 (-2624386194794001399102570946602754121767631) (10395907974164247703080831210440572809678539) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26444196834838772408512702055452723703837729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26444196834838772408512702055452723703837729 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26444196834838772408512702055452723703837729 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6675682901218190047321167228981219006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6675682901218190047321167228981219006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6675682901218190047321167228981219006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26444196834838772408512702055452723703837729 : Int) * 1 * (26702731604872760189284668915924876025000000 : Int) = (26444196834838772408512702055452723703837729 : Int) * 6675682901218190047321167228981219006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P01LogArgument / pow2z (2 : Int)) = N3.frac (26444196834838772408512702055452723703837729) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26444196834838772408512702055452723703837729 : Int) * 3 ≤ (4 : Int) * 26702731604872760189284668915924876025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27478335914974723531600569497341332988486813 rfl
  have hBridge42 : (q11EdgeS003G029082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt45 : (2 : Int) * 26702731604872760189284668915924876025000000 ≤ (26444196834838772408512702055452723703837729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25927127294770796846968768334508419061513187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26444196834838772408512702055452723703837729 : Int) - (Nat.log2 6675682901218190047321167228981219006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G029082P01LogDown_exact : rdn (q11EdgeS003G029082P01LogArgument / pow2z q11EdgeS003G029082P01LogK) = q11EdgeS003G029082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogArgument = N3.frac (26444196834838772408512702055452723703837729) (6675682901218190047321167228981219006250000) := rfl
  have hInt10 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26444196834838772408512702055452723703837729 : Int) * 1 * (26702731604872760189284668915924876025000000 : Int) = (26444196834838772408512702055452723703837729 : Int) * 6675682901218190047321167228981219006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P01LogArgument / pow2z q11EdgeS003G029082P01LogK) = N3.frac (26444196834838772408512702055452723703837729) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26702731604872760189284668915924876025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1088866200557 : Int) * 26702731604872760189284668915924876025000000 ≤ (26444196834838772408512702055452723703837729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11400302669591489990125427236390205028160704 rfl
  have hInt18 : (26444196834838772408512702055452723703837729 : Int) * 1099511627776 < ((1088866200557 : Int)+1) * 26702731604872760189284668915924876025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15302428935281270199159241679534670996839295 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P01LogArgument / pow2z q11EdgeS003G029082P01LogK)) = N3.frac (1088866200557) 1099511627776 := root129_rdn_cert (1088866200557 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P01LogDown = N3.frac (1088866200557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1088866200557 : Int) * 1099511627776 = (1088866200557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P01LogArgument / pow2z q11EdgeS003G029082P01LogK)) = q11EdgeS003G029082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P01LogUp_exact : rup (q11EdgeS003G029082P01LogArgument / pow2z q11EdgeS003G029082P01LogK) = q11EdgeS003G029082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogArgument = N3.frac (26444196834838772408512702055452723703837729) (6675682901218190047321167228981219006250000) := rfl
  have hInt10 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26444196834838772408512702055452723703837729 : Int) * 1 * (26702731604872760189284668915924876025000000 : Int) = (26444196834838772408512702055452723703837729 : Int) * 6675682901218190047321167228981219006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P01LogArgument / pow2z q11EdgeS003G029082P01LogK) = N3.frac (26444196834838772408512702055452723703837729) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26702731604872760189284668915924876025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1088866200558 : Int)-1) * 26702731604872760189284668915924876025000000 < (26444196834838772408512702055452723703837729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11400302669591489990125427236390205028160703 rfl
  have hInt18 : (26444196834838772408512702055452723703837729 : Int) * 1099511627776 ≤ (1088866200558 : Int) * 26702731604872760189284668915924876025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15302428935281270199159241679534670996839296 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P01LogArgument / pow2z q11EdgeS003G029082P01LogK)) = N3.frac (1088866200558) 1099511627776 := root129_rup_cert (1088866200558 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P01LogUp = N3.frac (544433100279) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1088866200558 : Int) * 549755813888 = (544433100279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P01LogArgument / pow2z q11EdgeS003G029082P01LogK)) = q11EdgeS003G029082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P01LogY_exact : logCoordinate q11EdgeS003G029082P01LogDown = q11EdgeS003G029082P01LogY := by
  have hBridge1 : q11EdgeS003G029082P01LogDown = N3.frac (1088866200557) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1088866200557 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-10645427219 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P01LogDown - (1 : Rat)) = N3.frac (-10645427219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1088866200557 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2188377828333 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P01LogDown + (1 : Rat)) = N3.frac (2188377828333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10645427219 : Int) * 1099511627776 * (2188377828333 : Int) = (-10645427219 : Int) * 1099511627776 * (2188377828333 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P01LogDown - (1 : Rat)) / (q11EdgeS003G029082P01LogDown + (1 : Rat))) = N3.frac (-10645427219) (2188377828333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P01LogDown = ((q11EdgeS003G029082P01LogDown - (1 : Rat)) / (q11EdgeS003G029082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P01LogDown = N3.frac (-10645427219) (2188377828333) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt23 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10645427219 : Int) * 2188377828333 = (-10645427219 : Int) * 2188377828333 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P01LogDown = q11EdgeS003G029082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P01LogH0 : Rat := ((138544463646595024836884301098115178594980442541868084850484980130119600136345914147054893825534391260849499301242040803681844 : Rat) / 138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695)
def q11EdgeS003G029082P01LogH1 : Rat := ((9643308253268532356286432513749013152484326906530413463208261767541055373326825065455327952516736509 : Rat) / 28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255)
def q11EdgeS003G029082P01LogH2 : Rat := ((1208186175969893191450861894677745272852396755978445117254226381425709562784 : Rat) / 6040828772251084419142123630577703272405037630508212368976648298660242215295)
def q11EdgeS003G029082P01LogH3 : Rat := ((252284112971001637681807494758565527253465551906215 : Rat) / 1765956287645940691399817134136425358378046084402717)
def q11EdgeS003G029082P01LogH4 : Rat := ((5853332515668900514201492 : Rat) / 52678972714934029393147779)
def q11EdgeS003G029082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P01LogP1 : Rat := ((113325120675026073961 : Rat) / 4788997519539457217558889)
def q11EdgeS003G029082P01LogP2 : Rat := ((12842582976009222125178601167201442229521 : Rat) / 22934497242155073914283339404369160498416182914321)
def q11EdgeS003G029082P01LogP3 : Rat := ((1455387265535280584256400661594131536659376537330511283602681 : Rat) / 109833250404565171257129520555958241316455229645603861254120878157458949369)
def q11EdgeS003G029082P01LogP4 : Rat := ((164931937495681888391642573666382752868597812046759560227841643873848391243889441 : Rat) / 525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041)
def q11EdgeS003G029082P01LogP5 : Rat := ((18690931719864007722300693169436732700764266359149364363006077325744001308504926869556498589772945801 : Rat) / 2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449)
def q11EdgeS003G029082P01LogP6 : Rat := ((2118152092682261316343575339125220922195802009638851758938450291217896042746633174710642092847991071980085830462670387761 : Rat) / 12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161)
theorem q11EdgeS003G029082P01LogH6_exact : hsum (q11EdgeS003G029082P01LogY ^ 2) 6 0 = q11EdgeS003G029082P01LogH6 := by
  have hBridge1 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt2 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge6 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge8 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P01LogH5_exact : hsum (q11EdgeS003G029082P01LogY ^ 2) 5 1 = q11EdgeS003G029082P01LogH5 := by
  have hBridge1 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt2 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge6 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge8 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113325120675026073961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4788997519539457217558889 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH6)) = q11EdgeS003G029082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 5 0 q11EdgeS003G029082P01LogH6 q11EdgeS003G029082P01LogH5 q11EdgeS003G029082P01LogH6_exact hBridge32
theorem q11EdgeS003G029082P01LogH4_exact : hsum (q11EdgeS003G029082P01LogY ^ 2) 4 2 = q11EdgeS003G029082P01LogH4 := by
  have hBridge1 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt2 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge6 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge8 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogH4 = N3.frac (5853332515668900514201492) (52678972714934029393147779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52678972714934029393147779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113325120675026073961 : Int) * (1 : Int) * (52678972714934029393147779 : Int) = (113325120675026073961 : Int) * 4788997519539457217558889 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH5) = N3.frac (113325120675026073961) (52678972714934029393147779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52678972714934029393147779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52678972714934029393147779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52678972714934029393147779 + (113325120675026073961 : Int) * 9) * (52678972714934029393147779 : Int) = (5853332515668900514201492 : Int) * 9 * 52678972714934029393147779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH5)) = N3.frac (5853332515668900514201492) (52678972714934029393147779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52678972714934029393147779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52678972714934029393147779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5853332515668900514201492 : Int) * 52678972714934029393147779 = (5853332515668900514201492 : Int) * 52678972714934029393147779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH5)) = q11EdgeS003G029082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 4 1 q11EdgeS003G029082P01LogH5 q11EdgeS003G029082P01LogH4 q11EdgeS003G029082P01LogH5_exact hBridge32
theorem q11EdgeS003G029082P01LogH3_exact : hsum (q11EdgeS003G029082P01LogY ^ 2) 3 3 = q11EdgeS003G029082P01LogH3 := by
  have hBridge1 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt2 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge6 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge8 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogH3 = N3.frac (252284112971001637681807494758565527253465551906215) (1765956287645940691399817134136425358378046084402717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P01LogH4 = N3.frac (5853332515668900514201492) (52678972714934029393147779) := rfl
  have hInt19 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52678972714934029393147779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (252279469663705813057116733448060765482578012057531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113325120675026073961 : Int) * (5853332515668900514201492 : Int) * (252279469663705813057116733448060765482578012057531 : Int) = (663329613689232098680187214965967269648549812 : Int) * 4788997519539457217558889 * 52678972714934029393147779 := rfl
  have hBridge23 : ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH4) = N3.frac (663329613689232098680187214965967269648549812) (252279469663705813057116733448060765482578012057531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252279469663705813057116733448060765482578012057531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1765956287645940691399817134136425358378046084402717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 252279469663705813057116733448060765482578012057531 + (663329613689232098680187214965967269648549812 : Int) * 7) * (1765956287645940691399817134136425358378046084402717 : Int) = (252284112971001637681807494758565527253465551906215 : Int) * 7 * 252279469663705813057116733448060765482578012057531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH4)) = N3.frac (252284112971001637681807494758565527253465551906215) (1765956287645940691399817134136425358378046084402717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1765956287645940691399817134136425358378046084402717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1765956287645940691399817134136425358378046084402717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252284112971001637681807494758565527253465551906215 : Int) * 1765956287645940691399817134136425358378046084402717 = (252284112971001637681807494758565527253465551906215 : Int) * 1765956287645940691399817134136425358378046084402717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH4)) = q11EdgeS003G029082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 3 2 q11EdgeS003G029082P01LogH4 q11EdgeS003G029082P01LogH3 q11EdgeS003G029082P01LogH4_exact hBridge32
theorem q11EdgeS003G029082P01LogH2_exact : hsum (q11EdgeS003G029082P01LogY ^ 2) 2 4 = q11EdgeS003G029082P01LogH2 := by
  have hBridge1 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt2 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge6 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge8 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogH2 = N3.frac (1208186175969893191450861894677745272852396755978445117254226381425709562784) (6040828772251084419142123630577703272405037630508212368976648298660242215295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P01LogH3 = N3.frac (252284112971001637681807494758565527253465551906215) (1765956287645940691399817134136425358378046084402717) := rfl
  have hInt19 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1765956287645940691399817134136425358378046084402717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1208165754450216883828424726115540654481007526101642473795329659732048443059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113325120675026073961 : Int) * (252284112971001637681807494758565527253465551906215 : Int) * (1208165754450216883828424726115540654481007526101642473795329659732048443059 : Int) = (4084303935261524487433712440923674277845975360528691779344338732223945 : Int) * 4788997519539457217558889 * 1765956287645940691399817134136425358378046084402717 := rfl
  have hBridge23 : ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH3) = N3.frac (4084303935261524487433712440923674277845975360528691779344338732223945) (1208165754450216883828424726115540654481007526101642473795329659732048443059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1208165754450216883828424726115540654481007526101642473795329659732048443059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6040828772251084419142123630577703272405037630508212368976648298660242215295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1208165754450216883828424726115540654481007526101642473795329659732048443059 + (4084303935261524487433712440923674277845975360528691779344338732223945 : Int) * 5) * (6040828772251084419142123630577703272405037630508212368976648298660242215295 : Int) = (1208186175969893191450861894677745272852396755978445117254226381425709562784 : Int) * 5 * 1208165754450216883828424726115540654481007526101642473795329659732048443059 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH3)) = N3.frac (1208186175969893191450861894677745272852396755978445117254226381425709562784) (6040828772251084419142123630577703272405037630508212368976648298660242215295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6040828772251084419142123630577703272405037630508212368976648298660242215295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6040828772251084419142123630577703272405037630508212368976648298660242215295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1208186175969893191450861894677745272852396755978445117254226381425709562784 : Int) * 6040828772251084419142123630577703272405037630508212368976648298660242215295 = (1208186175969893191450861894677745272852396755978445117254226381425709562784 : Int) * 6040828772251084419142123630577703272405037630508212368976648298660242215295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH3)) = q11EdgeS003G029082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 2 3 q11EdgeS003G029082P01LogH3 q11EdgeS003G029082P01LogH2 q11EdgeS003G029082P01LogH3_exact hBridge32
theorem q11EdgeS003G029082P01LogH1_exact : hsum (q11EdgeS003G029082P01LogY ^ 2) 1 5 = q11EdgeS003G029082P01LogH1 := by
  have hBridge1 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt2 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge6 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge8 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogH1 = N3.frac (9643308253268532356286432513749013152484326906530413463208261767541055373326825065455327952516736509) (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P01LogH2 = N3.frac (1208186175969893191450861894677745272852396755978445117254226381425709562784) (6040828772251084419142123630577703272405037630508212368976648298660242215295) := rfl
  have hInt19 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6040828772251084419142123630577703272405037630508212368976648298660242215295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113325120675026073961 : Int) * (1208186175969893191450861894677745272852396755978445117254226381425709562784 : Int) * (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 : Int) = (136917844189686433287262780679362678589366877472048108363471637823665041875752754034737357067424 : Int) * 4788997519539457217558889 * 6040828772251084419142123630577703272405037630508212368976648298660242215295 := rfl
  have hBridge23 : ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH2) = N3.frac (136917844189686433287262780679362678589366877472048108363471637823665041875752754034737357067424) (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 + (136917844189686433287262780679362678589366877472048108363471637823665041875752754034737357067424 : Int) * 3) * (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 : Int) = (9643308253268532356286432513749013152484326906530413463208261767541055373326825065455327952516736509 : Int) * 3 * 28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH2)) = N3.frac (9643308253268532356286432513749013152484326906530413463208261767541055373326825065455327952516736509) (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9643308253268532356286432513749013152484326906530413463208261767541055373326825065455327952516736509 : Int) * 28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 = (9643308253268532356286432513749013152484326906530413463208261767541055373326825065455327952516736509 : Int) * 28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH2)) = q11EdgeS003G029082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 1 4 q11EdgeS003G029082P01LogH2 q11EdgeS003G029082P01LogH1 q11EdgeS003G029082P01LogH2_exact hBridge32
theorem q11EdgeS003G029082P01LogH0_exact : hsum (q11EdgeS003G029082P01LogY ^ 2) 0 6 = q11EdgeS003G029082P01LogH0 := by
  have hBridge1 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt2 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge6 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge8 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P01LogH0 = N3.frac (138544463646595024836884301098115178594980442541868084850484980130119600136345914147054893825534391260849499301242040803681844) (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P01LogH1 = N3.frac (9643308253268532356286432513749013152484326906530413463208261767541055373326825065455327952516736509) (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255) := rfl
  have hInt19 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113325120675026073961 : Int) * (9643308253268532356286432513749013152484326906530413463208261767541055373326825065455327952516736509 : Int) * (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 : Int) = (1092829071508131331699608761321035562713641146461434914668593062109532465351324283301042778117670339507879354814582942149 : Int) * 4788997519539457217558889 * 28929514006273028009559435752905001369417212618958824245299694887709695124854847938103879645479007255 := rfl
  have hBridge23 : ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH1) = N3.frac (1092829071508131331699608761321035562713641146461434914668593062109532465351324283301042778117670339507879354814582942149) (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 + (1092829071508131331699608761321035562713641146461434914668593062109532465351324283301042778117670339507879354814582942149 : Int) * 1) * (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 : Int) = (138544463646595024836884301098115178594980442541868084850484980130119600136345914147054893825534391260849499301242040803681844 : Int) * 1 * 138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH1)) = N3.frac (138544463646595024836884301098115178594980442541868084850484980130119600136345914147054893825534391260849499301242040803681844) (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138544463646595024836884301098115178594980442541868084850484980130119600136345914147054893825534391260849499301242040803681844 : Int) * 138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 = (138544463646595024836884301098115178594980442541868084850484980130119600136345914147054893825534391260849499301242040803681844 : Int) * 138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P01LogY ^ 2) * q11EdgeS003G029082P01LogH1)) = q11EdgeS003G029082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 0 5 q11EdgeS003G029082P01LogH1 q11EdgeS003G029082P01LogH0 q11EdgeS003G029082P01LogH1_exact hBridge32
theorem q11EdgeS003G029082P01LogP0_exact : (q11EdgeS003G029082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P01LogP0 := by
  have hBridge1 : q11EdgeS003G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P01LogP1_exact : (q11EdgeS003G029082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P01LogP1 := by
  have hBridge1 : q11EdgeS003G029082P01LogP1 = N3.frac (113325120675026073961) (4788997519539457217558889) := rfl
  have hBridge2 : q11EdgeS003G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt4 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge8 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge10 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (113325120675026073961 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 1 * 4788997519539457217558889 := rfl
  have hBridge15 : (q11EdgeS003G029082P01LogP0 * (q11EdgeS003G029082P01LogY ^ 2)) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113325120675026073961 : Int) * 4788997519539457217558889 = (113325120675026073961 : Int) * 4788997519539457217558889 := rfl
  have hBridge19 : (q11EdgeS003G029082P01LogP0 * (q11EdgeS003G029082P01LogY ^ 2)) = q11EdgeS003G029082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 0 q11EdgeS003G029082P01LogP0 q11EdgeS003G029082P01LogP1 q11EdgeS003G029082P01LogP0_exact hBridge19
theorem q11EdgeS003G029082P01LogP2_exact : (q11EdgeS003G029082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P01LogP2 := by
  have hBridge1 : q11EdgeS003G029082P01LogP2 = N3.frac (12842582976009222125178601167201442229521) (22934497242155073914283339404369160498416182914321) := rfl
  have hBridge2 : q11EdgeS003G029082P01LogP1 = N3.frac (113325120675026073961) (4788997519539457217558889) := rfl
  have hBridge3 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt4 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge8 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge10 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge9.trans hBridge8
  have hInt11 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22934497242155073914283339404369160498416182914321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113325120675026073961 : Int) * (113325120675026073961 : Int) * (22934497242155073914283339404369160498416182914321 : Int) = (12842582976009222125178601167201442229521 : Int) * 4788997519539457217558889 * 4788997519539457217558889 := rfl
  have hBridge15 : (q11EdgeS003G029082P01LogP1 * (q11EdgeS003G029082P01LogY ^ 2)) = N3.frac (12842582976009222125178601167201442229521) (22934497242155073914283339404369160498416182914321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22934497242155073914283339404369160498416182914321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22934497242155073914283339404369160498416182914321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12842582976009222125178601167201442229521 : Int) * 22934497242155073914283339404369160498416182914321 = (12842582976009222125178601167201442229521 : Int) * 22934497242155073914283339404369160498416182914321 := rfl
  have hBridge19 : (q11EdgeS003G029082P01LogP1 * (q11EdgeS003G029082P01LogY ^ 2)) = q11EdgeS003G029082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 1 q11EdgeS003G029082P01LogP1 q11EdgeS003G029082P01LogP2 q11EdgeS003G029082P01LogP1_exact hBridge19
theorem q11EdgeS003G029082P01LogP3_exact : (q11EdgeS003G029082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P01LogP3 := by
  have hBridge1 : q11EdgeS003G029082P01LogP3 = N3.frac (1455387265535280584256400661594131536659376537330511283602681) (109833250404565171257129520555958241316455229645603861254120878157458949369) := rfl
  have hBridge2 : q11EdgeS003G029082P01LogP2 = N3.frac (12842582976009222125178601167201442229521) (22934497242155073914283339404369160498416182914321) := rfl
  have hBridge3 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt4 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge8 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge10 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge9.trans hBridge8
  have hInt11 : (22934497242155073914283339404369160498416182914321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109833250404565171257129520555958241316455229645603861254120878157458949369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12842582976009222125178601167201442229521 : Int) * (113325120675026073961 : Int) * (109833250404565171257129520555958241316455229645603861254120878157458949369 : Int) = (1455387265535280584256400661594131536659376537330511283602681 : Int) * 22934497242155073914283339404369160498416182914321 * 4788997519539457217558889 := rfl
  have hBridge15 : (q11EdgeS003G029082P01LogP2 * (q11EdgeS003G029082P01LogY ^ 2)) = N3.frac (1455387265535280584256400661594131536659376537330511283602681) (109833250404565171257129520555958241316455229645603861254120878157458949369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109833250404565171257129520555958241316455229645603861254120878157458949369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109833250404565171257129520555958241316455229645603861254120878157458949369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1455387265535280584256400661594131536659376537330511283602681 : Int) * 109833250404565171257129520555958241316455229645603861254120878157458949369 = (1455387265535280584256400661594131536659376537330511283602681 : Int) * 109833250404565171257129520555958241316455229645603861254120878157458949369 := rfl
  have hBridge19 : (q11EdgeS003G029082P01LogP2 * (q11EdgeS003G029082P01LogY ^ 2)) = q11EdgeS003G029082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 2 q11EdgeS003G029082P01LogP2 q11EdgeS003G029082P01LogP3 q11EdgeS003G029082P01LogP2_exact hBridge19
theorem q11EdgeS003G029082P01LogP4_exact : (q11EdgeS003G029082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P01LogP4 := by
  have hBridge1 : q11EdgeS003G029082P01LogP4 = N3.frac (164931937495681888391642573666382752868597812046759560227841643873848391243889441) (525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041) := rfl
  have hBridge2 : q11EdgeS003G029082P01LogP3 = N3.frac (1455387265535280584256400661594131536659376537330511283602681) (109833250404565171257129520555958241316455229645603861254120878157458949369) := rfl
  have hBridge3 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt4 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge8 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge10 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge9.trans hBridge8
  have hInt11 : (109833250404565171257129520555958241316455229645603861254120878157458949369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1455387265535280584256400661594131536659376537330511283602681 : Int) * (113325120675026073961 : Int) * (525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041 : Int) = (164931937495681888391642573666382752868597812046759560227841643873848391243889441 : Int) * 109833250404565171257129520555958241316455229645603861254120878157458949369 * 4788997519539457217558889 := rfl
  have hBridge15 : (q11EdgeS003G029082P01LogP3 * (q11EdgeS003G029082P01LogY ^ 2)) = N3.frac (164931937495681888391642573666382752868597812046759560227841643873848391243889441) (525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164931937495681888391642573666382752868597812046759560227841643873848391243889441 : Int) * 525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041 = (164931937495681888391642573666382752868597812046759560227841643873848391243889441 : Int) * 525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041 := rfl
  have hBridge19 : (q11EdgeS003G029082P01LogP3 * (q11EdgeS003G029082P01LogY ^ 2)) = q11EdgeS003G029082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 3 q11EdgeS003G029082P01LogP3 q11EdgeS003G029082P01LogP4 q11EdgeS003G029082P01LogP3_exact hBridge19
theorem q11EdgeS003G029082P01LogP5_exact : (q11EdgeS003G029082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P01LogP5 := by
  have hBridge1 : q11EdgeS003G029082P01LogP5 = N3.frac (18690931719864007722300693169436732700764266359149364363006077325744001308504926869556498589772945801) (2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449) := rfl
  have hBridge2 : q11EdgeS003G029082P01LogP4 = N3.frac (164931937495681888391642573666382752868597812046759560227841643873848391243889441) (525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041) := rfl
  have hBridge3 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt4 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge8 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge10 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge9.trans hBridge8
  have hInt11 : (525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164931937495681888391642573666382752868597812046759560227841643873848391243889441 : Int) * (113325120675026073961 : Int) * (2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449 : Int) = (18690931719864007722300693169436732700764266359149364363006077325744001308504926869556498589772945801 : Int) * 525991163750418691082898831871000024898494774890160440823630816140176274997360871601888720826891041 * 4788997519539457217558889 := rfl
  have hBridge15 : (q11EdgeS003G029082P01LogP4 * (q11EdgeS003G029082P01LogY ^ 2)) = N3.frac (18690931719864007722300693169436732700764266359149364363006077325744001308504926869556498589772945801) (2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18690931719864007722300693169436732700764266359149364363006077325744001308504926869556498589772945801 : Int) * 2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449 = (18690931719864007722300693169436732700764266359149364363006077325744001308504926869556498589772945801 : Int) * 2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449 := rfl
  have hBridge19 : (q11EdgeS003G029082P01LogP4 * (q11EdgeS003G029082P01LogY ^ 2)) = q11EdgeS003G029082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 4 q11EdgeS003G029082P01LogP4 q11EdgeS003G029082P01LogP5 q11EdgeS003G029082P01LogP4_exact hBridge19
theorem q11EdgeS003G029082P01LogP6_exact : (q11EdgeS003G029082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P01LogP6 := by
  have hBridge1 : q11EdgeS003G029082P01LogP6 = N3.frac (2118152092682261316343575339125220922195802009638851758938450291217896042746633174710642092847991071980085830462670387761) (12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161) := rfl
  have hBridge2 : q11EdgeS003G029082P01LogP5 = N3.frac (18690931719864007722300693169436732700764266359149364363006077325744001308504926869556498589772945801) (2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449) := rfl
  have hBridge3 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hInt4 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge8 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge10 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge9.trans hBridge8
  have hInt11 : (2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18690931719864007722300693169436732700764266359149364363006077325744001308504926869556498589772945801 : Int) * (113325120675026073961 : Int) * (12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161 : Int) = (2118152092682261316343575339125220922195802009638851758938450291217896042746633174710642092847991071980085830462670387761 : Int) * 2518970378500427576464592754351888319262140525467665880283096573401045283706919324050392596050114065281999844034313204013449 * 4788997519539457217558889 := rfl
  have hBridge15 : (q11EdgeS003G029082P01LogP5 * (q11EdgeS003G029082P01LogY ^ 2)) = N3.frac (2118152092682261316343575339125220922195802009638851758938450291217896042746633174710642092847991071980085830462670387761) (12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2118152092682261316343575339125220922195802009638851758938450291217896042746633174710642092847991071980085830462670387761 : Int) * 12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161 = (2118152092682261316343575339125220922195802009638851758938450291217896042746633174710642092847991071980085830462670387761 : Int) * 12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161 := rfl
  have hBridge19 : (q11EdgeS003G029082P01LogP5 * (q11EdgeS003G029082P01LogY ^ 2)) = q11EdgeS003G029082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01LogY ^ 2) 5 q11EdgeS003G029082P01LogP5 q11EdgeS003G029082P01LogP6 q11EdgeS003G029082P01LogP5_exact hBridge19
def q11EdgeS003G029082P01LogPositive : QI := ⟨((189193684123 : Rat) / 137438953472), ((756774736493 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082P01LogPositive_exact : logPos q11EdgeS003G029082P01LogArgument q11EdgeS003G029082P01LogK = q11EdgeS003G029082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P01LogArgument q11EdgeS003G029082P01LogK q11EdgeS003G029082P01LogDown q11EdgeS003G029082P01LogUp q11EdgeS003G029082P01LogY q11EdgeS003G029082P01LogH0 q11EdgeS003G029082P01LogP6 q11EdgeS003G029082P01LogPositive
    q11EdgeS003G029082P01LogDown_exact q11EdgeS003G029082P01LogUp_exact q11EdgeS003G029082P01LogY_exact q11EdgeS003G029082P01LogH0_exact q11EdgeS003G029082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P01LogDown = N3.frac (1088866200557) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P01LogUp = N3.frac (544433100279) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082P01LogY = N3.frac (-10645427219) (2188377828333) := rfl
  have hBridge7 : q11EdgeS003G029082P01LogH0 = N3.frac (138544463646595024836884301098115178594980442541868084850484980130119600136345914147054893825534391260849499301242040803681844) (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695) := rfl
  have hBridge8 : q11EdgeS003G029082P01LogP6 = N3.frac (2118152092682261316343575339125220922195802009638851758938450291217896042746633174710642092847991071980085830462670387761) (12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1088866200557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1088866200556 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2188377828333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2188377828332 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10645427219 : Int) * 1 < (0 : Int) * 2188377828333 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10645427218 rfl
  have hBridge16 : q11EdgeS003G029082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082P01LogY) = N3.frac (10645427219) (2188377828333) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10645427219) (2188377828333))
  have hInt18 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10645427219 : Int) * (138544463646595024836884301098115178594980442541868084850484980130119600136345914147054893825534391260849499301242040803681844 : Int) * (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 : Int) = (-1474865004345218674068549174063666911812050979807868057574754352827849353016852905660495335417498845948842988923963501678623337533711836 : Int) * 2188377828333 * 138543370817523516705552601489353857559417728900721623415570311537057490603880562822771592782756273590509991421887226220739695 := rfl
  have hBridge22 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0) = N3.frac (-1474865004345218674068549174063666911812050979807868057574754352827849353016852905660495335417498845948842988923963501678623337533711836) (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1474865004345218674068549174063666911812050979807868057574754352827849353016852905660495335417498845948842988923963501678623337533711836 : Int) * (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 : Int) = (-2949730008690437348137098348127333823624101959615736115149508705655698706033705811320990670834997691897685977847927003357246675067423672 : Int) * 1 * 303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) = N3.frac (-2949730008690437348137098348127333823624101959615736115149508705655698706033705811320990670834997691897685977847927003357246675067423672) (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26399152125753241403673170266435896763894316195571797438007455576054774177196016918552975889913017686084491465957650081696513189390797177136231029723665905195613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10645427219 : Int) * (2118152092682261316343575339125220922195802009638851758938450291217896042746633174710642092847991071980085830462670387761 : Int) * (26399152125753241403673170266435896763894316195571797438007455576054774177196016918552975889913017686084491465957650081696513189390797177136231029723665905195613 : Int) = (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659 : Int) * 2188377828333 * 12063342894431915355627219621515938987995224978384942547592503623056480021473791440461534113221387850024300882242149040777924368008972700389305498161 := rfl
  have hBridge32 : ((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) = N3.frac (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659) (26399152125753241403673170266435896763894316195571797438007455576054774177196016918552975889913017686084491465957650081696513189390797177136231029723665905195613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2188377828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10645427219 : Int) * (-10645427219 : Int) * (4788997519539457217558889 : Int) = (113325120675026073961 : Int) * 2188377828333 * 2188377828333 := rfl
  have hBridge37 : (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) = N3.frac (113325120675026073961) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082P01LogY ^ 2) = (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogY) := pow_two q11EdgeS003G029082P01LogY
  have hBridge39 : (q11EdgeS003G029082P01LogY ^ 2) = N3.frac (113325120675026073961) (4788997519539457217558889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4788997519539457217558889 - (113325120675026073961 : Int) * 1) * (4788997519539457217558889 : Int) = (4788884194418782191484928 : Int) * 1 * 4788997519539457217558889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2)) = N3.frac (4788884194418782191484928) (4788997519539457217558889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26399152125753241403673170266435896763894316195571797438007455576054774177196016918552975889913017686084491465957650081696513189390797177136231029723665905195613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4788997519539457217558889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26398527425680175369114512231201604473392967671878290047537844597153802252568962091236889727701352154805642835122702153388380975260331558990551763484020389707776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4788884194418782191484928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659 : Int) * 4788997519539457217558889 * (26398527425680175369114512231201604473392967671878290047537844597153802252568962091236889727701352154805642835122702153388380975260331558990551763484020389707776 : Int) = (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659 : Int) * 26399152125753241403673170266435896763894316195571797438007455576054774177196016918552975889913017686084491465957650081696513189390797177136231029723665905195613 * (4788884194418782191484928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))) = N3.frac (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659) (26398527425680175369114512231201604473392967671878290047537844597153802252568962091236889727701352154805642835122702153388380975260331558990551763484020389707776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26398527425680175369114512231201604473392967671878290047537844597153802252568962091236889727701352154805642835122702153388380975260331558990551763484020389707776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659 : Int) * (13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888 : Int) = (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659 : Int) * 1 * 26398527425680175369114512231201604473392967671878290047537844597153802252568962091236889727701352154805642835122702153388380975260331558990551763484020389707776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2)))) = N3.frac (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659) (13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G029082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G029082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G029082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((544433100279 : Int) * 1099511627776 - (1088866200557 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G029082P01LogUp - q11EdgeS003G029082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1088866200557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1088866200557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1088866200557 : Int) = (1 : Int) * 1099511627776 * (1088866200557 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082P01LogUp - q11EdgeS003G029082P01LogDown) / q11EdgeS003G029082P01LogDown) = N3.frac (1) (1088866200557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (725959504206204822650649086358044123018306610976652976307290726421729561945646457509014467511787184257155177965874309218180476819659117872240173495810560716963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2949730008690437348137098348127333823624101959615736115149508705655698706033705811320990670834997691897685977847927003357246675067423672 : Int) * 13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888 - (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659 : Int) * 303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435) * (725959504206204822650649086358044123018306610976652976307290726421729561945646457509014467511787184257155177965874309218180476819659117872240173495810560716963840 : Int) = (-7062957708210206226384631346953084198920044596078419511395596130415557543115115680320969982978084294560414668232468550335910585656564051575226209877553351874053 : Int) * 303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 * 13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) = N3.frac (-7062957708210206226384631346953084198920044596078419511395596130415557543115115680320969982978084294560414668232468550335910585656564051575226209877553351874053) (725959504206204822650649086358044123018306610976652976307290726421729561945646457509014467511787184257155177965874309218180476819659117872240173495810560716963840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (725959504206204822650649086358044123018306610976652976307290726421729561945646457509014467511787184257155177965874309218180476819659117872240173495810560716963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (69232893391247255578102978359035885145025883767762467985848496095822292513432164908315130950144499231067197605693274423425719911542808329795853948193603584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7062957708210206226384631346953084198920044596078419511395596130415557543115115680320969982978084294560414668232468550335910585656564051575226209877553351874053 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 725959504206204822650649086358044123018306610976652976307290726421729561945646457509014467511787184257155177965874309218180476819659117872240173495810560716963840) * (69232893391247255578102978359035885145025883767762467985848496095822292513432164908315130950144499231067197605693274423425719911542808329795853948193603584000000000000000000000 : Int) = (95303593575882249339382266253580765694216854779474058885384785037152373064592867709189146409889776317276853194972157824735076463294793423304726467481585297068528047914082097931 : Int) * 725959504206204822650649086358044123018306610976652976307290726421729561945646457509014467511787184257155177965874309218180476819659117872240173495810560716963840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) + ((q11EdgeS003G029082P01LogK : Rat) * L2.lo)) = N3.frac (95303593575882249339382266253580765694216854779474058885384785037152373064592867709189146409889776317276853194972157824735076463294793423304726467481585297068528047914082097931) (69232893391247255578102978359035885145025883767762467985848496095822292513432164908315130950144499231067197605693274423425719911542808329795853948193603584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2949730008690437348137098348127333823624101959615736115149508705655698706033705811320990670834997691897685977847927003357246675067423672 : Int) * 13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888 + (22548633941421555335474666470900782454531471960944332874509405275809467193367396318673051784171129387125793925563530709296233866659 : Int) * 303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435) * (241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280 : Int) = (-2354319236070068742128210448157578155121224503058735399865503353472365209137079688041645134213014301096667024392810951359028784357575573254412610618322542180521 : Int) * 303185240959585640309254248649970776225254785083740117606740000340134126540690698812606674574011590250031855545768026921375428628988778435 * 13199263712840087684557256115600802236696483835939145023768922298576901126284481045618444863850676077402821417561351076694190487630165779495275881742010194853888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) = N3.frac (-2354319236070068742128210448157578155121224503058735399865503353472365209137079688041645134213014301096667024392810951359028784357575573254412610618322542180521) (241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1088866200557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2354319236070068742128210448157578155121224503058735399865503353472365209137079688041645134213014301096667024392810951359028784357575573254412610618322542180521 : Int) * 1088866200557 + (1 : Int) * 241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280) * (241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280 : Int) = (-2354319235847831610258121917752975902474709023977228646806999259352404959001885243285029938112486224329657827738075713807708053591964048253966501446386104973481 : Int) * 241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280 * 1088866200557 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) + ((q11EdgeS003G029082P01LogUp - q11EdgeS003G029082P01LogDown) / q11EdgeS003G029082P01LogDown)) = N3.frac (-2354319235847831610258121917752975902474709023977228646806999259352404959001885243285029938112486224329657827738075713807708053591964048253966501446386104973481) (241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23077631130415751859367659453011961715008627922587489328616165365274097504477388302771710316714833077022399201897758141141906637180936109931951316064534528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2354319235847831610258121917752975902474709023977228646806999259352404959001885243285029938112486224329657827738075713807708053591964048253966501446386104973481 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280) * (23077631130415751859367659453011961715008627922587489328616165365274097504477388302771710316714833077022399201897758141141906637180936109931951316064534528000000000000000000000 : Int) = (31767864525315277297655206578358129368546439579940819089095547203238249333842892644043494006840316119296976924824812234551784901827825978965805570692616180333689976078261903783 : Int) * 241986501402068274216883028786014707672768870325550992102430242140576520648548819169671489170595728085718392655291436406060158939886372624080057831936853572321280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) + ((q11EdgeS003G029082P01LogUp - q11EdgeS003G029082P01LogDown) / q11EdgeS003G029082P01LogDown)) + ((q11EdgeS003G029082P01LogK : Rat) * L2.hi)) = N3.frac (31767864525315277297655206578358129368546439579940819089095547203238249333842892644043494006840316119296976924824812234551784901827825978965805570692616180333689976078261903783) (23077631130415751859367659453011961715008627922587489328616165365274097504477388302771710316714833077022399201897758141141906637180936109931951316064534528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (69232893391247255578102978359035885145025883767762467985848496095822292513432164908315130950144499231067197605693274423425719911542808329795853948193603584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1513549472984 : Int) * 69232893391247255578102978359035885145025883767762467985848496095822292513432164908315130950144499231067197605693274423425719911542808329795853948193603584000000000000000000000 ≤ (95303593575882249339382266253580765694216854779474058885384785037152373064592867709189146409889776317276853194972157824735076463294793423304726467481585297068528047914082097931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40888347774379084982899781534951882378804329358937976402441946167779627635841433225740473521257312063981407344354402134670787085599203938443837921792220326324128889014851731456 rfl
  have hInt115 : (95303593575882249339382266253580765694216854779474058885384785037152373064592867709189146409889776317276853194972157824735076463294793423304726467481585297068528047914082097931 : Int) * 1099511627776 < ((1513549472984 : Int)+1) * 69232893391247255578102978359035885145025883767762467985848496095822292513432164908315130950144499231067197605693274423425719911542808329795853948193603584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28344545616868170595203196824084002766221554408824491583406549928042664877590731682574657428887187167085790261338872288754932825943604391352016026401383257675871110985148268543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) + ((q11EdgeS003G029082P01LogK : Rat) * L2.lo))) = N3.frac (1513549472984) 1099511627776 := root129_rdn_cert (1513549472984 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23077631130415751859367659453011961715008627922587489328616165365274097504477388302771710316714833077022399201897758141141906637180936109931951316064534528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1513549472986 : Int)-1) * 23077631130415751859367659453011961715008627922587489328616165365274097504477388302771710316714833077022399201897758141141906637180936109931951316064534528000000000000000000000 < (31767864525315277297655206578358129368546439579940819089095547203238249333842892644043494006840316119296976924824812234551784901827825978965805570692616180333689976078261903783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13855070457239852512882090840581240629713823516870109063711525424891792991352881372673414571132278297403637267266890371653844547492681433213657078955298370344246597295022276607 rfl
  have hInt119 : (31767864525315277297655206578358129368546439579940819089095547203238249333842892644043494006840316119296976924824812234551784901827825978965805570692616180333689976078261903783 : Int) * 1099511627776 ≤ (1513549472986 : Int) * 23077631130415751859367659453011961715008627922587489328616165365274097504477388302771710316714833077022399201897758141141906637180936109931951316064534528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9222560673175899346485568612430721085294804405717380264904639940382304513124506930098295745582554779618761934630867769488062089688254676718294237109236157655753402704977723392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) + ((q11EdgeS003G029082P01LogUp - q11EdgeS003G029082P01LogDown) / q11EdgeS003G029082P01LogDown)) + ((q11EdgeS003G029082P01LogK : Rat) * L2.hi))) = N3.frac (1513549472986) 1099511627776 := root129_rup_cert (1513549472986 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082P01LogPositive.lo = N3.frac (189193684123) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G029082P01LogPositive.hi = N3.frac (756774736493) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1513549472984 : Int) * 137438953472 = (189193684123 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) + ((q11EdgeS003G029082P01LogK : Rat) * L2.lo))) = q11EdgeS003G029082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1513549472986 : Int) * 549755813888 = (756774736493 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082P01LogY * q11EdgeS003G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P01LogY) * q11EdgeS003G029082P01LogP6) / ((1 : Rat) - (q11EdgeS003G029082P01LogY ^ 2))))) + ((q11EdgeS003G029082P01LogUp - q11EdgeS003G029082P01LogDown) / q11EdgeS003G029082P01LogDown)) + ((q11EdgeS003G029082P01LogK : Rat) * L2.hi))) = q11EdgeS003G029082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082P01LogValue : QI := ⟨((189193684123 : Rat) / 137438953472), ((756774736493 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082P01LogValue_exact : logI q11EdgeS003G029082P01LogArgument = q11EdgeS003G029082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P01LogArgument q11EdgeS003G029082P01LogK q11EdgeS003G029082P01LogPositive q11EdgeS003G029082P01LogValue q11EdgeS003G029082P01LogK_exact q11EdgeS003G029082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P01LogArgument = N3.frac (26444196834838772408512702055452723703837729) (6675682901218190047321167228981219006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6675682901218190047321167228981219006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6675682901218190047321167228981219006249999 rfl
  have hInt7 : (0 : Int) * 6675682901218190047321167228981219006250000 < (26444196834838772408512702055452723703837729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26444196834838772408512702055452723703837728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P01LogPositive.lo = N3.frac (189193684123) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G029082P01LogPositive.hi = N3.frac (756774736493) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G029082P01LogValue.lo = N3.frac (189193684123) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G029082P01LogValue.hi = N3.frac (756774736493) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (189193684123 : Int) * 137438953472 = (189193684123 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G029082P01LogPositive.lo = q11EdgeS003G029082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (756774736493 : Int) * 549755813888 = (756774736493 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G029082P01LogPositive.hi = q11EdgeS003G029082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P01AtanMagnitude : Rat := ((5034522748869814140527 : Rat) / 1047748789525000000000)
def q11EdgeS003G029082P01AtanReduced : Rat := ((1047748789525000000000 : Rat) / 5034522748869814140527)
def q11EdgeS003G029082P01AtanRatio : Rat := ((-843527590769814140527 : Rat) / 21185839785004256562108)
def q11EdgeS003G029082P01AtanDown : Rat := ((-43777749847 : Rat) / 1099511627776)
def q11EdgeS003G029082P01AtanUp : Rat := ((-21888874923 : Rat) / 549755813888)
def q11EdgeS003G029082P01AtanIndex : Nat := 1
theorem q11EdgeS003G029082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P01AtanArgument = q11EdgeS003G029082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P01AtanArgument = N3.frac (5034522748869814140527) (1047748789525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1047748789525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047748789524999999999 rfl
  have hInt5 : (0 : Int) * 1047748789525000000000 ≤ (5034522748869814140527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5034522748869814140527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P01AtanMagnitude = N3.frac (5034522748869814140527) (1047748789525000000000) := rfl
  have hInt8 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034522748869814140527 : Int) * 1047748789525000000000 = (5034522748869814140527 : Int) * 1047748789525000000000 := rfl
  have hBridge11 : q11EdgeS003G029082P01AtanArgument = q11EdgeS003G029082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P01AtanMagnitude = q11EdgeS003G029082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P01AtanMagnitude = N3.frac (5034522748869814140527) (1047748789525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1047748789525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047748789524999999999 rfl
  have hInt5 : (1 : Int) * 1047748789525000000000 < (5034522748869814140527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3986773959344814140526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1047748789525000000000 * (5034522748869814140527 : Int) = (1047748789525000000000 : Int) * 1 * (5034522748869814140527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P01AtanMagnitude) = N3.frac (1047748789525000000000) (5034522748869814140527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P01AtanReduced = N3.frac (1047748789525000000000) (5034522748869814140527) := rfl
  have hInt14 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047748789525000000000 : Int) * 5034522748869814140527 = (1047748789525000000000 : Int) * 5034522748869814140527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P01AtanMagnitude) = q11EdgeS003G029082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P01AtanIndex_exact : atIdx q11EdgeS003G029082P01AtanReduced = q11EdgeS003G029082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P01AtanReduced = N3.frac (1047748789525000000000) (5034522748869814140527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5034522748869814140527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034522748869814140526 rfl
  have hInt12 : (1 : Int) * 5034522748869814140527 ≤ (1047748789525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3347467567330185859473 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5034522748869814140527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034522748869814140526 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1047748789525000000000 : Int) * 8 < (3 : Int) * 5034522748869814140527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6721577930409442421580 rfl
  have hBridge25 : q11EdgeS003G029082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082P01AtanIndex]
theorem q11EdgeS003G029082P01AtanRatio_exact : (q11EdgeS003G029082P01AtanReduced - (q11EdgeS003G029082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P01AtanReduced * ((q11EdgeS003G029082P01AtanIndex : Rat) / 4)) = q11EdgeS003G029082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P01AtanReduced = N3.frac (1047748789525000000000) (5034522748869814140527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20138090995479256562108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1047748789525000000000 : Int) * 4 - (1 : Int) * 5034522748869814140527) * (20138090995479256562108 : Int) = (-843527590769814140527 : Int) * 5034522748869814140527 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082P01AtanReduced - ((q11EdgeS003G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-843527590769814140527) (20138090995479256562108) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1047748789525000000000 : Int) * (1 : Int) * (5034522748869814140527 : Int) = (261937197381250000000 : Int) * 5034522748869814140527 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082P01AtanReduced * ((q11EdgeS003G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (261937197381250000000) (5034522748869814140527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5034522748869814140527 + (261937197381250000000 : Int) * 1) * (5034522748869814140527 : Int) = (5296459946251064140527 : Int) * 1 * 5034522748869814140527 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P01AtanReduced * ((q11EdgeS003G029082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5296459946251064140527) (5034522748869814140527) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20138090995479256562108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5034522748869814140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21185839785004256562108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5296459946251064140527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-843527590769814140527 : Int) * 5034522748869814140527 * (21185839785004256562108 : Int) = (-843527590769814140527 : Int) * 20138090995479256562108 * (5296459946251064140527 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P01AtanReduced - ((q11EdgeS003G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P01AtanReduced * ((q11EdgeS003G029082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-843527590769814140527) (21185839785004256562108) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P01AtanRatio = N3.frac (-843527590769814140527) (21185839785004256562108) := rfl
  have hInt35 : (21185839785004256562108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21185839785004256562108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-843527590769814140527 : Int) * 21185839785004256562108 = (-843527590769814140527 : Int) * 21185839785004256562108 := rfl
  have hBridge38 : ((q11EdgeS003G029082P01AtanReduced - ((q11EdgeS003G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P01AtanReduced * ((q11EdgeS003G029082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P01AtanDown_exact : rdn q11EdgeS003G029082P01AtanRatio = q11EdgeS003G029082P01AtanDown := by
  have hBridge1 : q11EdgeS003G029082P01AtanRatio = N3.frac (-843527590769814140527) (21185839785004256562108) := rfl
  have hInt2 : 0 < (21185839785004256562108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-43777749847 : Int) * 21185839785004256562108 ≤ (-843527590769814140527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5250667030348062519524 rfl
  have hInt4 : (-843527590769814140527 : Int) * 1099511627776 < ((-43777749847 : Int)+1) * 21185839785004256562108 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15935172754656194042583 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P01AtanRatio) = N3.frac (-43777749847) 1099511627776 := root129_rdn_cert (-43777749847 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-43777749847 : Int) * 1099511627776 = (-43777749847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P01AtanRatio) = q11EdgeS003G029082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P01AtanUp_exact : rup q11EdgeS003G029082P01AtanRatio = q11EdgeS003G029082P01AtanUp := by
  have hBridge1 : q11EdgeS003G029082P01AtanRatio = N3.frac (-843527590769814140527) (21185839785004256562108) := rfl
  have hInt2 : 0 < (21185839785004256562108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-43777749846 : Int)-1) * 21185839785004256562108 < (-843527590769814140527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5250667030348062519523 rfl
  have hInt4 : (-843527590769814140527 : Int) * 1099511627776 ≤ (-43777749846 : Int) * 21185839785004256562108 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15935172754656194042584 rfl
  have hBridge5 : (rup q11EdgeS003G029082P01AtanRatio) = N3.frac (-43777749846) 1099511627776 := root129_rup_cert (-43777749846 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P01AtanUp = N3.frac (-21888874923) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-43777749846 : Int) * 549755813888 = (-21888874923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P01AtanRatio) = q11EdgeS003G029082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P01AtanH0 : Rat := ((8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G029082P01AtanH1 : Rat := ((2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G029082P01AtanH2 : Rat := ((1223040250324184245267452196222735650463492057419134852792373117011484066613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G029082P01AtanH3 : Rat := ((144510492505523849145674971836076475093600032278559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G029082P01AtanH4 : Rat := ((13280935593325922345057255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G029082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P01AtanP1 : Rat := ((1916491381666508523409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G029082P01AtanP2 : Rat := ((3672939216002002842397004087434845500981281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G029082P01AtanP3 : Rat := ((7039156352852781019619864732663299938178788484192141459859306929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G029082P01AtanP4 : Rat := ((13490482484445407292766851518681141007989211540737119152996556744714555255133912400961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G029082P01AtanP5 : Rat := ((25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G029082P01AtanP6 : Rat := ((49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G029082P01AtanH6_exact : hsum (-q11EdgeS003G029082P01AtanDown ^ 2) 6 0 = q11EdgeS003G029082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge8 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (-1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P01AtanH5_exact : hsum (-q11EdgeS003G029082P01AtanDown ^ 2) 5 1 = q11EdgeS003G029082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge8 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (-1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1916491381666508523409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH6)) = q11EdgeS003G029082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P01AtanDown ^ 2) 5 0 q11EdgeS003G029082P01AtanH6 q11EdgeS003G029082P01AtanH5 q11EdgeS003G029082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee82698929dc2851 : q11EdgeS003G029082P01AtanH4 = N3.frac (13280935593325922345057255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanH4_exact : hsum (-q11EdgeS003G029082P01AtanDown ^ 2) 4 2 = q11EdgeS003G029082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge8 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (-1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P01AtanH4 = N3.frac (13280935593325922345057255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee82698929dc2851
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1916491381666508523409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1916491381666508523409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH5) = N3.frac (-1916491381666508523409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1916491381666508523409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280935593325922345057255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH5)) = N3.frac (13280935593325922345057255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280935593325922345057255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280935593325922345057255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH5)) = q11EdgeS003G029082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P01AtanDown ^ 2) 4 1 q11EdgeS003G029082P01AtanH5 q11EdgeS003G029082P01AtanH4 q11EdgeS003G029082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f98279fe855d8348 : q11EdgeS003G029082P01AtanH3 = N3.frac (144510492505523849145674971836076475093600032278559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanH3_exact : hsum (-q11EdgeS003G029082P01AtanDown ^ 2) 3 3 = q11EdgeS003G029082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge8 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (-1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P01AtanH3 = N3.frac (144510492505523849145674971836076475093600032278559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f98279fe855d8348
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P01AtanH4 = N3.frac (13280935593325922345057255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee82698929dc2851
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1916491381666508523409 : Int) * (13280935593325922345057255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-25452798605077108069975228976506264619612782295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH4) = N3.frac (-25452798605077108069975228976506264619612782295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-25452798605077108069975228976506264619612782295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144510492505523849145674971836076475093600032278559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH4)) = N3.frac (144510492505523849145674971836076475093600032278559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144510492505523849145674971836076475093600032278559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144510492505523849145674971836076475093600032278559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH4)) = q11EdgeS003G029082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P01AtanDown ^ 2) 3 2 q11EdgeS003G029082P01AtanH4 q11EdgeS003G029082P01AtanH3 q11EdgeS003G029082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4965ce961de0282a : q11EdgeS003G029082P01AtanH2 = N3.frac (1223040250324184245267452196222735650463492057419134852792373117011484066613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanH2_exact : hsum (-q11EdgeS003G029082P01AtanDown ^ 2) 2 4 = q11EdgeS003G029082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge8 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (-1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P01AtanH2 = N3.frac (1223040250324184245267452196222735650463492057419134852792373117011484066613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4965ce961de0282a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P01AtanH3 = N3.frac (144510492505523849145674971836076475093600032278559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f98279fe855d8348
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1916491381666508523409 : Int) * (144510492505523849145674971836076475093600032278559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-276953113447219026754594358421376200990856623133817037179996096860287631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH3) = N3.frac (-276953113447219026754594358421376200990856623133817037179996096860287631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-276953113447219026754594358421376200990856623133817037179996096860287631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223040250324184245267452196222735650463492057419134852792373117011484066613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH3)) = N3.frac (1223040250324184245267452196222735650463492057419134852792373117011484066613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223040250324184245267452196222735650463492057419134852792373117011484066613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223040250324184245267452196222735650463492057419134852792373117011484066613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH3)) = q11EdgeS003G029082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P01AtanDown ^ 2) 2 3 q11EdgeS003G029082P01AtanH3 q11EdgeS003G029082P01AtanH2 q11EdgeS003G029082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2af3eb2042448bb2 : q11EdgeS003G029082P01AtanH1 = N3.frac (2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanH1_exact : hsum (-q11EdgeS003G029082P01AtanDown ^ 2) 1 5 = q11EdgeS003G029082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge8 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (-1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P01AtanH1 = N3.frac (2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2af3eb2042448bb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P01AtanH2 = N3.frac (1223040250324184245267452196222735650463492057419134852792373117011484066613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4965ce961de0282a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1916491381666508523409 : Int) * (1223040250324184245267452196222735650463492057419134852792373117011484066613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2343946099177548313224407948766064289946620848870694287505513875445506878358955386686961225843717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH2) = N3.frac (-2343946099177548313224407948766064289946620848870694287505513875445506878358955386686961225843717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2343946099177548313224407948766064289946620848870694287505513875445506878358955386686961225843717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH2)) = N3.frac (2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH2)) = q11EdgeS003G029082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P01AtanDown ^ 2) 1 4 q11EdgeS003G029082P01AtanH2 q11EdgeS003G029082P01AtanH1 q11EdgeS003G029082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_19601184ea2646ac : q11EdgeS003G029082P01AtanH0 = N3.frac (8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanH0_exact : hsum (-q11EdgeS003G029082P01AtanDown ^ 2) 0 6 = q11EdgeS003G029082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge8 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (-1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P01AtanH0 = N3.frac (8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19601184ea2646ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P01AtanH1 = N3.frac (2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2af3eb2042448bb2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1916491381666508523409 : Int) * (2464721080389473596853025662677066628076177102473063255001327543159218276398280879889834249185901563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4723616708778191879401315639957713862695601428605742895816746852310537392540793321914907792124797320218579914095555188267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH1) = N3.frac (-4723616708778191879401315639957713862695601428605742895816746852310537392540793321914907792124797320218579914095555188267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4723616708778191879401315639957713862695601428605742895816746852310537392540793321914907792124797320218579914095555188267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH1)) = N3.frac (8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P01AtanDown ^ 2)) * q11EdgeS003G029082P01AtanH1)) = q11EdgeS003G029082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P01AtanDown ^ 2) 0 5 q11EdgeS003G029082P01AtanH1 q11EdgeS003G029082P01AtanH0 q11EdgeS003G029082P01AtanH1_exact hBridge33
theorem q11EdgeS003G029082P01AtanP0_exact : (q11EdgeS003G029082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0df5c790fc693bf : q11EdgeS003G029082P01AtanP1 = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanP1_exact : (q11EdgeS003G029082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P01AtanP1 = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0df5c790fc693bf
  have hBridge2 : q11EdgeS003G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge10 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1916491381666508523409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P01AtanP0 * (q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1916491381666508523409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1916491381666508523409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P01AtanP0 * (q11EdgeS003G029082P01AtanDown ^ 2)) = q11EdgeS003G029082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01AtanDown ^ 2) 0 q11EdgeS003G029082P01AtanP0 q11EdgeS003G029082P01AtanP1 q11EdgeS003G029082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b7759abe8b617e6 : q11EdgeS003G029082P01AtanP2 = N3.frac (3672939216002002842397004087434845500981281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanP2_exact : (q11EdgeS003G029082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P01AtanP2 = N3.frac (3672939216002002842397004087434845500981281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b7759abe8b617e6
  have hBridge2 : q11EdgeS003G029082P01AtanP1 = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0df5c790fc693bf
  have hBridge3 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge10 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1916491381666508523409 : Int) * (1916491381666508523409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3672939216002002842397004087434845500981281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P01AtanP1 * (q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (3672939216002002842397004087434845500981281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3672939216002002842397004087434845500981281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3672939216002002842397004087434845500981281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P01AtanP1 * (q11EdgeS003G029082P01AtanDown ^ 2)) = q11EdgeS003G029082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01AtanDown ^ 2) 1 q11EdgeS003G029082P01AtanP1 q11EdgeS003G029082P01AtanP2 q11EdgeS003G029082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e0153011b96f057 : q11EdgeS003G029082P01AtanP3 = N3.frac (7039156352852781019619864732663299938178788484192141459859306929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanP3_exact : (q11EdgeS003G029082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P01AtanP3 = N3.frac (7039156352852781019619864732663299938178788484192141459859306929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e0153011b96f057
  have hBridge2 : q11EdgeS003G029082P01AtanP2 = N3.frac (3672939216002002842397004087434845500981281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b7759abe8b617e6
  have hBridge3 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge10 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3672939216002002842397004087434845500981281 : Int) * (1916491381666508523409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7039156352852781019619864732663299938178788484192141459859306929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P01AtanP2 * (q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (7039156352852781019619864732663299938178788484192141459859306929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7039156352852781019619864732663299938178788484192141459859306929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7039156352852781019619864732663299938178788484192141459859306929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P01AtanP2 * (q11EdgeS003G029082P01AtanDown ^ 2)) = q11EdgeS003G029082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01AtanDown ^ 2) 2 q11EdgeS003G029082P01AtanP2 q11EdgeS003G029082P01AtanP3 q11EdgeS003G029082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5222aca3430d34db : q11EdgeS003G029082P01AtanP4 = N3.frac (13490482484445407292766851518681141007989211540737119152996556744714555255133912400961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanP4_exact : (q11EdgeS003G029082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P01AtanP4 = N3.frac (13490482484445407292766851518681141007989211540737119152996556744714555255133912400961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5222aca3430d34db
  have hBridge2 : q11EdgeS003G029082P01AtanP3 = N3.frac (7039156352852781019619864732663299938178788484192141459859306929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e0153011b96f057
  have hBridge3 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge10 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7039156352852781019619864732663299938178788484192141459859306929 : Int) * (1916491381666508523409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13490482484445407292766851518681141007989211540737119152996556744714555255133912400961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P01AtanP3 * (q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (13490482484445407292766851518681141007989211540737119152996556744714555255133912400961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13490482484445407292766851518681141007989211540737119152996556744714555255133912400961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13490482484445407292766851518681141007989211540737119152996556744714555255133912400961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P01AtanP3 * (q11EdgeS003G029082P01AtanDown ^ 2)) = q11EdgeS003G029082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01AtanDown ^ 2) 3 q11EdgeS003G029082P01AtanP3 q11EdgeS003G029082P01AtanP4 q11EdgeS003G029082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_77d116ad26c7ee0f : q11EdgeS003G029082P01AtanP5 = N3.frac (25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanP5_exact : (q11EdgeS003G029082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P01AtanP5 = N3.frac (25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77d116ad26c7ee0f
  have hBridge2 : q11EdgeS003G029082P01AtanP4 = N3.frac (13490482484445407292766851518681141007989211540737119152996556744714555255133912400961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5222aca3430d34db
  have hBridge3 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge10 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13490482484445407292766851518681141007989211540737119152996556744714555255133912400961 : Int) * (1916491381666508523409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P01AtanP4 * (q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P01AtanP4 * (q11EdgeS003G029082P01AtanDown ^ 2)) = q11EdgeS003G029082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01AtanDown ^ 2) 4 q11EdgeS003G029082P01AtanP4 q11EdgeS003G029082P01AtanP5 q11EdgeS003G029082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c761ec36c0161f09 : q11EdgeS003G029082P01AtanP6 = N3.frac (49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanP6_exact : (q11EdgeS003G029082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P01AtanP6 = N3.frac (49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c761ec36c0161f09
  have hBridge2 : q11EdgeS003G029082P01AtanP5 = N3.frac (25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77d116ad26c7ee0f
  have hBridge3 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43777749847 : Int) * (-43777749847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1916491381666508523409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P01AtanDown ^ 2) = (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanDown) := pow_two q11EdgeS003G029082P01AtanDown
  have hBridge10 : (q11EdgeS003G029082P01AtanDown ^ 2) = N3.frac (1916491381666508523409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25854393415962611202404900803032801600875092531138626499706760462023090245293377105540217838066670062596049 : Int) * (1916491381666508523409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P01AtanP5 * (q11EdgeS003G029082P01AtanDown ^ 2)) = N3.frac (49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P01AtanP5 * (q11EdgeS003G029082P01AtanDown ^ 2)) = q11EdgeS003G029082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P01AtanDown ^ 2) 5 q11EdgeS003G029082P01AtanP5 q11EdgeS003G029082P01AtanP6 q11EdgeS003G029082P01AtanP5_exact hBridge19
def q11EdgeS003G029082P01AtanSeries : QI := ⟨((-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491 : Rat) / (3465 * 2 ^ 520)), ((-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G029082P01AtanShifted : QI := ⟨((232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973 : Rat) / (330448150634765625 * 2 ^ 520)), ((232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G029082P01AtanPositive : QI := ⟨((1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029 : Rat) / (330448150634765625 * 2 ^ 520)), ((1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G029082P01AtanValue : QI := ⟨((750753287971 : Rat) / 549755813888), ((187688321993 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_b056c35ec9629194 : q11EdgeS003G029082P01AtanSeries.lo = N3.frac (-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4ff3a7099ce237b : q11EdgeS003G029082P01AtanSeries.hi = N3.frac (-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanSeries_exact : atser q11EdgeS003G029082P01AtanRatio = q11EdgeS003G029082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P01AtanRatio q11EdgeS003G029082P01AtanDown q11EdgeS003G029082P01AtanUp q11EdgeS003G029082P01AtanH0 q11EdgeS003G029082P01AtanP6 q11EdgeS003G029082P01AtanSeries
    q11EdgeS003G029082P01AtanDown_exact q11EdgeS003G029082P01AtanUp_exact q11EdgeS003G029082P01AtanH0_exact q11EdgeS003G029082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P01AtanDown = N3.frac (-43777749847) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P01AtanUp = N3.frac (-21888874923) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082P01AtanH0 = N3.frac (8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19601184ea2646ac
  have hBridge7 : q11EdgeS003G029082P01AtanP6 = N3.frac (49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c761ec36c0161f09
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-43777749847 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43777749846 rfl
  have hBridge11 : q11EdgeS003G029082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-43777749847 : Int) * (8942772210862360071278358615350478430689734970724653729062417923561033472895813946069806241323552788605185910971474509359573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-391494444785835535348465072967570538970504345219111759266590245706624090813226597624497926432421808168857100857438023823480446968735331 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanH0) = N3.frac (-391494444785835535348465072967570538970504345219111759266590245706624090813226597624497926432421808168857100857438023823480446968735331) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G029082P01AtanDown) = N3.frac (43777749847) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43777749847) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43777749847 : Int) * (49549722159907665766971650384039195392334627837496361088041655754702741365127805539404195222137843822850076927872147220227411041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2169175341704790324564170305253209377328780358785758262485072348745064605327704360088097759857103123428684850333093123005872019005343860727 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G029082P01AtanDown) * q11EdgeS003G029082P01AtanP6) = N3.frac (2169175341704790324564170305253209377328780358785758262485072348745064605327704360088097759857103123428684850333093123005872019005343860727) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2169175341704790324564170305253209377328780358785758262485072348745064605327704360088097759857103123428684850333093123005872019005343860727 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (166859641669599255735705408096400721332983104521981404806544026826543431179054181545238289219777163340668065410237932538913232231180296979 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G029082P01AtanDown) * q11EdgeS003G029082P01AtanP6) / (13 : Rat)) = N3.frac (166859641669599255735705408096400721332983104521981404806544026826543431179054181545238289219777163340668065410237932538913232231180296979) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-391494444785835535348465072967570538970504345219111759266590245706624090813226597624497926432421808168857100857438023823480446968735331 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (166859641669599255735705408096400721332983104521981404806544026826543431179054181545238289219777163340668065410237932538913232231180296979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanH0) - (((-q11EdgeS003G029082P01AtanDown) * q11EdgeS003G029082P01AtanP6) / (13 : Rat))) = N3.frac (-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-391494444785835535348465072967570538970504345219111759266590245706624090813226597624497926432421808168857100857438023823480446968735331 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (166859641669599255735705408096400721332983104521981404806544026826543431179054181545238289219777163340668065410237932538913232231180296979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-473287742537290411093048613377210638117114423855167907598575381060788869283798332228962047067591172031695419272268989446620420529610254013191467754700506072021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanH0) + (((-q11EdgeS003G029082P01AtanDown) * q11EdgeS003G029082P01AtanP6) / (13 : Rat))) = N3.frac (-473287742537290411093048613377210638117114423855167907598575381060788869283798332228962047067591172031695419272268989446620420529610254013191467754700506072021) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-21888874923 : Int) * 1099511627776 - (-43777749847 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G029082P01AtanUp - q11EdgeS003G029082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-473287742537290411093048613377210638117114423855167907598575381060788869283798332228962047067591172031695419272268989446620420529610254013191467754700506072021 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanH0) + (((-q11EdgeS003G029082P01AtanDown) * q11EdgeS003G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P01AtanUp - q11EdgeS003G029082P01AtanDown)) = N3.frac (-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G029082P01AtanSeries.lo = N3.frac (-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b056c35ec9629194
  have hBridge53 : q11EdgeS003G029082P01AtanSeries.hi = N3.frac (-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4ff3a7099ce237b
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanH0) - (((-q11EdgeS003G029082P01AtanDown) * q11EdgeS003G029082P01AtanP6) / (13 : Rat))) = q11EdgeS003G029082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G029082P01AtanDown * q11EdgeS003G029082P01AtanH0) + (((-q11EdgeS003G029082P01AtanDown) * q11EdgeS003G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P01AtanUp - q11EdgeS003G029082P01AtanDown)) = q11EdgeS003G029082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_768519a9224b79dd : q11EdgeS003G029082P01AtanShifted.lo = N3.frac (232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a09df0b5a4c4a2a5 : q11EdgeS003G029082P01AtanShifted.hi = N3.frac (232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanShifted_exact : atanS q11EdgeS003G029082P01AtanReduced = q11EdgeS003G029082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P01AtanReduced q11EdgeS003G029082P01AtanRatio q11EdgeS003G029082P01AtanIndex q11EdgeS003G029082P01AtanSeries q11EdgeS003G029082P01AtanShifted
    q11EdgeS003G029082P01AtanIndex_exact q11EdgeS003G029082P01AtanRatio_exact q11EdgeS003G029082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P01AtanSeries.lo = N3.frac (-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b056c35ec9629194
  have hBridge9 : q11EdgeS003G029082P01AtanSeries.hi = N3.frac (-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4ff3a7099ce237b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-473287742537290412249385930147533480365552901963224906436148295398120004593148438136908025138436650140196763565324731397450113822559126507860167116779964136491 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082P01AtanSeries.lo) = N3.frac (232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-473287742526473552366203700295473403715881102605749015034241256023061890418696419153951559193874311384580419592200189130284746581277526777462733846114210612181 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082P01AtanSeries.hi) = N3.frac (232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P01AtanShifted.lo = N3.frac (232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_768519a9224b79dd
  have hBridge21 : q11EdgeS003G029082P01AtanShifted.hi = N3.frac (232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a09df0b5a4c4a2a5
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082P01AtanSeries.lo) = q11EdgeS003G029082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082P01AtanSeries.hi) = q11EdgeS003G029082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b11fc5012df65848 : q11EdgeS003G029082P01AtanPositive.lo = N3.frac (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4846408228fa8e6c : q11EdgeS003G029082P01AtanPositive.hi = N3.frac (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P01AtanPositive_exact : atanP q11EdgeS003G029082P01AtanMagnitude = q11EdgeS003G029082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P01AtanMagnitude q11EdgeS003G029082P01AtanReduced q11EdgeS003G029082P01AtanShifted q11EdgeS003G029082P01AtanPositive
    q11EdgeS003G029082P01AtanReduced_exact q11EdgeS003G029082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P01AtanMagnitude = N3.frac (5034522748869814140527) (1047748789525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1047748789525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047748789524999999999 rfl
  have hInt7 : (1 : Int) * 1047748789525000000000 < (5034522748869814140527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3986773959344814140526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS003G029082P01AtanShifted.lo = N3.frac (232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_768519a9224b79dd
  have hBridge24 : q11EdgeS003G029082P01AtanShifted.hi = N3.frac (232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a09df0b5a4c4a2a5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (232725874830760805858231779741543549565410535811390313493068847270772913158086273971233984891859831197782981676565842105238357226097072890966840252842980060004191316520351291 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P01AtanShifted.hi) = N3.frac (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (232725874829729229710487719821765427682773122249922864409764858557503234334805573776967248568023007069038759690938049527479406138121277058953132046753505220305345547779819973 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P01AtanShifted.lo) = N3.frac (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P01AtanPositive.lo = N3.frac (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b11fc5012df65848
  have hBridge46 : q11EdgeS003G029082P01AtanPositive.hi = N3.frac (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4846408228fa8e6c
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P01AtanShifted.hi) = q11EdgeS003G029082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P01AtanShifted.lo) = q11EdgeS003G029082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P01AtanValue_exact : atanI q11EdgeS003G029082P01AtanArgument = q11EdgeS003G029082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P01AtanArgument q11EdgeS003G029082P01AtanMagnitude q11EdgeS003G029082P01AtanPositive q11EdgeS003G029082P01AtanValue
    q11EdgeS003G029082P01AtanMagnitude_exact q11EdgeS003G029082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P01AtanArgument = N3.frac (5034522748869814140527) (1047748789525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1047748789525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047748789524999999999 rfl
  have hInt7 : (0 : Int) * 1047748789525000000000 ≤ (5034522748869814140527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5034522748869814140527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P01AtanPositive.lo = N3.frac (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b11fc5012df65848
  have hBridge10 : q11EdgeS003G029082P01AtanPositive.hi = N3.frac (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4846408228fa8e6c
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1501506575942 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 480334858414412208900637388098850084749848633629517399454201438180726100867899603821716863777850052984349126803102086858009770217063749178032537585757862651765938243453845504 rfl
  have hInt13 : (1548918200435431265678150422401948639429161219106450190959837485550197637163813853152504934161977657378115235707884395926317736270805395986502680668588938720263879432106265029 : Int) * 1099511627776 < ((1501506575942 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 653894987221600949058932841851913021493217835324404550101759020864584259586320129445336223213075737468433109247097477746684009176085539514945797223960921348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P01AtanPositive.lo) = N3.frac (1501506575942) 1099511627776 := root129_rdn_cert (1501506575942 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1501506575944 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 480334988394860362808060112654281567127125393890963310225373726863141879216945435518158732654907159643860713200128269286009407611109678861296658643279457508716702187957256191 rfl
  have hInt17 : (1548918200436462841831565631549906827101596483817671455574356806608236925734874355641998222288085580173194723128466817456340598539032189641539857771644160003427616874895390267 : Int) * 1099511627776 ≤ (1501506575944 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 653894857241152795151510117296481539115941075062958639330586732182168481237274297748894354336018630808921522850071295318684371782039609831681676166439326491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G029082P01AtanPositive.hi) = N3.frac (1501506575944) 1099511627776 := root129_rup_cert (1501506575944 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P01AtanValue.lo = N3.frac (750753287971) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G029082P01AtanValue.hi = N3.frac (187688321993) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1501506575942 : Int) * 549755813888 = (750753287971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P01AtanPositive.lo) = q11EdgeS003G029082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1501506575944 : Int) * 137438953472 = (187688321993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P01AtanPositive.hi) = q11EdgeS003G029082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P01 : EV := ⟨⟨((-29475743501 : Rat) / 549755813888), ((-29475743499 : Rat) / 549755813888)⟩, ⟨((189193684123 : Rat) / 274877906944), ((756774736493 : Rat) / 1099511627776)⟩, ⟨((750753287971 : Rat) / 549755813888), ((187688321993 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G029082P01AtU_exact : edge q11EdgeS003G029082P01U q11EdgeS003G029082Y = q11EdgeS003G029082P01 := by
  refine q11Edge082_exact q11EdgeS003G029082P01U q11EdgeS003G029082Y q11EdgeS003G029082P01LogArgument q11EdgeS003G029082P01AtanArgument q11EdgeS003G029082P01LogValue q11EdgeS003G029082P01AtanValue q11EdgeS003G029082P01
    q11EdgeS003G029082P01LogArgument_exact q11EdgeS003G029082P01AtanArgument_exact q11EdgeS003G029082P01LogValue_exact q11EdgeS003G029082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P01U = N3.frac (5034522748869814140527) (2583734293850315802500) := rfl
  have hBridge5 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (2583734293850315802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2583734293850315802499 rfl
  have hInt18 : (0 : Int) * 2583734293850315802500 ≤ (5034522748869814140527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5034522748869814140527 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P01LogValue.lo = N3.frac (189193684123) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G029082P01LogValue.hi = N3.frac (756774736493) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (189193684123 : Int) * (274877906944 : Int) = (189193684123 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.lo) = N3.frac (189193684123) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (756774736493 : Int) * (1099511627776 : Int) = (756774736493 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.hi) = N3.frac (756774736493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P01AtanValue.lo = N3.frac (750753287971) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G029082P01AtanValue.hi = N3.frac (187688321993) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((189193684123 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-85684222821 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.lo) - (1 : Rat)) = N3.frac (-85684222821) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5034522748869814140527 : Int) * (-85684222821 : Int) * (710211474793008658624607682560000 : Int) = (-431379169011554580737772074366667 : Int) * 2583734293850315802500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.lo) - (1 : Rat))) = N3.frac (-431379169011554580737772074366667) (710211474793008658624607682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (750753287971 : Int) * (4438821717456304116403798016 : Int) = (2458127652198528104074296875 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P01AtanValue.lo) = N3.frac (2458127652198528104074296875) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (710211474793008658624607682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-431379169011554580737772074366667 : Int) * 4438821717456304116403798016 + (2458127652198528104074296875 : Int) * 710211474793008658624607682560000) * (710211474793008658624607682560000 : Int) = (-38078744659790084085884574366667 : Int) * 710211474793008658624607682560000 * 4438821717456304116403798016 := rfl
  have hBridge57 : ((q11EdgeS003G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P01AtanValue.lo)) = N3.frac (-38078744659790084085884574366667) (710211474793008658624607682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((756774736493 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-342736891283 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.hi) - (1 : Rat)) = N3.frac (-342736891283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5034522748869814140527 : Int) * (-342736891283 : Int) * (2840845899172034634498430730240000 : Int) = (-1725516676041183800202218483326141 : Int) * 2583734293850315802500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1725516676041183800202218483326141) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1109705429364076029100949504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (187688321993 : Int) * (1109705429364076029100949504 : Int) = (614531913050450579760390625 : Int) * 1033493717540126321 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P01AtanValue.hi) = N3.frac (614531913050450579760390625) (1109705429364076029100949504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1109705429364076029100949504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1725516676041183800202218483326141 : Int) * 1109705429364076029100949504 + (614531913050450579760390625 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (-152314978632030316015618483326141 : Int) * 2840845899172034634498430730240000 * 1109705429364076029100949504 := rfl
  have hBridge77 : ((q11EdgeS003G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P01AtanValue.hi)) = N3.frac (-152314978632030316015618483326141) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (710211474793008658624607682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-58951487002 : Int) * 710211474793008658624607682560000 ≤ (-38078744659790084085884574366667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378837891647153649042224639377408 rfl
  have hInt80 : (-38078744659790084085884574366667 : Int) * 1099511627776 < ((-58951487002 : Int)+1) * 710211474793008658624607682560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331373583145855009582383043182591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P01AtanValue.lo))) = N3.frac (-58951487002) 1099511627776 := root129_rdn_cert (-58951487002 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-58951486998 : Int)-1) * 2840845899172034634498430730240000 < (-152314978632030316015618483326141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 832354125899594838327830547267583 rfl
  have hInt84 : (-152314978632030316015618483326141 : Int) * 1099511627776 ≤ (-58951486998 : Int) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2008491773272439796170600182972416 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P01AtanValue.hi))) = N3.frac (-58951486998) 1099511627776 := root129_rup_cert (-58951486998 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P01.g.lo = N3.frac (-29475743501) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-58951487002 : Int) * 549755813888 = (-29475743501 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P01AtanValue.lo))) = q11EdgeS003G029082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P01.g.hi = N3.frac (-29475743499) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-58951486998 : Int) * 549755813888 = (-29475743499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P01AtanValue.hi))) = q11EdgeS003G029082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P01.l.lo = N3.frac (189193684123) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (189193684123 : Int) * 274877906944 = (189193684123 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.lo) = q11EdgeS003G029082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P01.l.hi = N3.frac (756774736493) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (756774736493 : Int) * 1099511627776 = (756774736493 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P01LogValue.hi) = q11EdgeS003G029082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P01.a.lo = N3.frac (750753287971) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (750753287971 : Int) * 549755813888 = (750753287971 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G029082P01AtanValue.lo = q11EdgeS003G029082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P01.a.hi = N3.frac (187688321993) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (187688321993 : Int) * 137438953472 = (187688321993 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G029082P01AtanValue.hi = q11EdgeS003G029082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P01_exact : edge (q11EdgeS003G029082X - pinnedEdge 1) q11EdgeS003G029082Y = q11EdgeS003G029082P01 := by
  rw [q11EdgeS003G029082P01U_exact]
  exact q11EdgeS003G029082P01AtU_exact

end Li2Lean.P0.Q11Data
end
