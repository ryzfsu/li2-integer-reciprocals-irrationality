/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G014.Coordinates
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
def q11EdgeS001G014082F00U : Rat := ((36337649072516590461 : Rat) / 12521866988326445000)
def q11EdgeS001G014082F00LogArgument : Rat := ((1321858148535899704762038270088396192521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082F00AtanArgument : Rat := ((12112549690838863487 : Rat) / 399083452500000000)
theorem q11EdgeS001G014082F00U_exact : q11EdgeS001G014082X + frequencyEdge 0 = q11EdgeS001G014082F00U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 2 + (1 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (36337649072516590461 : Int) * 12521866988326445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G014082X + frequencyEdge 0) = N3.frac (36337649072516590461) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082F00U = N3.frac (36337649072516590461) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36337649072516590461 : Int) * 12521866988326445000 = (36337649072516590461 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X + frequencyEdge 0) = q11EdgeS001G014082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082F00LogArgument_exact : q11EdgeS001G014082F00U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082F00LogArgument := by
  have hBridge1 : q11EdgeS001G014082F00U = N3.frac (36337649072516590461) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36337649072516590461 : Int) * (36337649072516590461 : Int) * (156797152873339593881901886338025000000 : Int) = (1320424740117365826955788270088396192521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082F00U * q11EdgeS001G014082F00U) = N3.frac (1320424740117365826955788270088396192521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00U ^ 2) = (q11EdgeS001G014082F00U * q11EdgeS001G014082F00U) := pow_two q11EdgeS001G014082F00U
  have hBridge8 : (q11EdgeS001G014082F00U ^ 2) = N3.frac (1320424740117365826955788270088396192521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1320424740117365826955788270088396192521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (1321858148535899704762038270088396192521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082F00U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (1321858148535899704762038270088396192521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082F00LogArgument = N3.frac (1321858148535899704762038270088396192521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1321858148535899704762038270088396192521 : Int) * 156797152873339593881901886338025000000 = (1321858148535899704762038270088396192521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082F00U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082F00AtanArgument_exact : q11EdgeS001G014082F00U / q11EdgeS001G014082Y = q11EdgeS001G014082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G014082F00U = N3.frac (36337649072516590461) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36337649072516590461 : Int) * 2504373397665289 * (399083452500000000 : Int) = (12112549690838863487 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082F00U / q11EdgeS001G014082Y) = N3.frac (12112549690838863487) (399083452500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082F00AtanArgument = N3.frac (12112549690838863487) (399083452500000000) := rfl
  have hInt10 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12112549690838863487 : Int) * 399083452500000000 = (12112549690838863487 : Int) * 399083452500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082F00U / q11EdgeS001G014082Y) = q11EdgeS001G014082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082F00LogK : Int := 3
def q11EdgeS001G014082F00LogDown : Rat := ((579330674199 : Rat) / 549755813888)
def q11EdgeS001G014082F00LogUp : Rat := ((1158661348399 : Rat) / 1099511627776)
def q11EdgeS001G014082F00LogY : Rat := ((29574860311 : Rat) / 1129086488087)
theorem q11EdgeS001G014082F00LogK_exact : logRed q11EdgeS001G014082F00LogArgument = q11EdgeS001G014082F00LogK := by
  have hBridge1 : q11EdgeS001G014082F00LogArgument = N3.frac (1321858148535899704762038270088396192521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6812322354079543897720057302467709881 : Int) * 1321858148535899704762038270088396192521 + (-57430403863694297794564600667312298194 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082F00LogArgument.num = (1321858148535899704762038270088396192521 : Int) ∧ q11EdgeS001G014082F00LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (6812322354079543897720057302467709881) (-57430403863694297794564600667312298194) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1321858148535899704762038270088396192521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1321858148535899704762038270088396192521 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1321858148535899704762038270088396192521 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1254377222986716751055215090704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1321858148535899704762038270088396192521 : Int) * 1 * (1254377222986716751055215090704200000000 : Int) = (1321858148535899704762038270088396192521 : Int) * 156797152873339593881901886338025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082F00LogArgument / pow2z (3 : Int)) = N3.frac (1321858148535899704762038270088396192521) (1254377222986716751055215090704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1254377222986716751055215090704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254377222986716751055215090704199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1321858148535899704762038270088396192521 : Int) * 3 ≤ (4 : Int) * 1254377222986716751055215090704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1051934446339167889934745552551611422437 rfl
  have hBridge42 : (q11EdgeS001G014082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1254377222986716751055215090704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254377222986716751055215090704199999999 rfl
  have hInt45 : (2 : Int) * 1254377222986716751055215090704200000000 ≤ (1321858148535899704762038270088396192521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1456819999634265612175684628856788577563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G014082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1321858148535899704762038270088396192521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G014082F00LogDown_exact : rdn (q11EdgeS001G014082F00LogArgument / pow2z q11EdgeS001G014082F00LogK) = q11EdgeS001G014082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogArgument = N3.frac (1321858148535899704762038270088396192521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1254377222986716751055215090704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1321858148535899704762038270088396192521 : Int) * 1 * (1254377222986716751055215090704200000000 : Int) = (1321858148535899704762038270088396192521 : Int) * 156797152873339593881901886338025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F00LogArgument / pow2z q11EdgeS001G014082F00LogK) = N3.frac (1321858148535899704762038270088396192521) (1254377222986716751055215090704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1254377222986716751055215090704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158661348398 : Int) * 1254377222986716751055215090704200000000 ≤ (1321858148535899704762038270088396192521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148723935057310731253381686093787063296 rfl
  have hInt18 : (1321858148535899704762038270088396192521 : Int) * 1099511627776 < ((1158661348398 : Int)+1) * 1254377222986716751055215090704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1105653287929406019801833404610412936703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082F00LogArgument / pow2z q11EdgeS001G014082F00LogK)) = N3.frac (1158661348398) 1099511627776 := root129_rdn_cert (1158661348398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F00LogDown = N3.frac (579330674199) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158661348398 : Int) * 549755813888 = (579330674199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082F00LogArgument / pow2z q11EdgeS001G014082F00LogK)) = q11EdgeS001G014082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F00LogUp_exact : rup (q11EdgeS001G014082F00LogArgument / pow2z q11EdgeS001G014082F00LogK) = q11EdgeS001G014082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogArgument = N3.frac (1321858148535899704762038270088396192521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1254377222986716751055215090704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1321858148535899704762038270088396192521 : Int) * 1 * (1254377222986716751055215090704200000000 : Int) = (1321858148535899704762038270088396192521 : Int) * 156797152873339593881901886338025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F00LogArgument / pow2z q11EdgeS001G014082F00LogK) = N3.frac (1321858148535899704762038270088396192521) (1254377222986716751055215090704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1254377222986716751055215090704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158661348399 : Int)-1) * 1254377222986716751055215090704200000000 < (1321858148535899704762038270088396192521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148723935057310731253381686093787063295 rfl
  have hInt18 : (1321858148535899704762038270088396192521 : Int) * 1099511627776 ≤ (1158661348399 : Int) * 1254377222986716751055215090704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1105653287929406019801833404610412936704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082F00LogArgument / pow2z q11EdgeS001G014082F00LogK)) = N3.frac (1158661348399) 1099511627776 := root129_rup_cert (1158661348399 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F00LogUp = N3.frac (1158661348399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158661348399 : Int) * 1099511627776 = (1158661348399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082F00LogArgument / pow2z q11EdgeS001G014082F00LogK)) = q11EdgeS001G014082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F00LogY_exact : logCoordinate q11EdgeS001G014082F00LogDown = q11EdgeS001G014082F00LogY := by
  have hBridge1 : q11EdgeS001G014082F00LogDown = N3.frac (579330674199) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((579330674199 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (29574860311 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082F00LogDown - (1 : Rat)) = N3.frac (29574860311) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((579330674199 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1129086488087 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082F00LogDown + (1 : Rat)) = N3.frac (1129086488087) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29574860311 : Int) * 549755813888 * (1129086488087 : Int) = (29574860311 : Int) * 549755813888 * (1129086488087 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082F00LogDown - (1 : Rat)) / (q11EdgeS001G014082F00LogDown + (1 : Rat))) = N3.frac (29574860311) (1129086488087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082F00LogDown = ((q11EdgeS001G014082F00LogDown - (1 : Rat)) / (q11EdgeS001G014082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082F00LogDown = N3.frac (29574860311) (1129086488087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt23 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29574860311 : Int) * 1129086488087 = (29574860311 : Int) * 1129086488087 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082F00LogDown = q11EdgeS001G014082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082F00LogH0 : Rat := ((11670103137683898038812869063984901402322109785711753499524738838132501877482340858121930148605602769711903825267829849221932 : Rat) / 11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785)
def q11EdgeS001G014082F00LogH1 : Rat := ((3051957627064281421544638029274615782258700394956341361793265001021228427845779352715433470895251107 : Rat) / 9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265)
def q11EdgeS001G014082F00LogH2 : Rat := ((1436512449701234858908263892998065867678508941484985037814640608267566991712 : Rat) / 7179042097677567816285350387166882807358204005905426178700255685320569136185)
def q11EdgeS001G014082F00LogH3 : Rat := ((160981459109400305984237988231122968880531467436495 : Rat) / 1126268856840967580550393150924170659638941480012373)
def q11EdgeS001G014082F00LogH4 : Rat := ((14031071324648723589265748 : Rat) / 126208793460482884099037331)
def q11EdgeS001G014082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F00LogP1 : Rat := ((874672362415163016721 : Rat) / 1274836297580635192919569)
def q11EdgeS001G014082F00LogP2 : Rat := ((765051741572922277073165460456881325591841 : Rat) / 1625207585629101847836065152848731110590103145761)
def q11EdgeS001G014082F00LogP3 : Rat := ((669169614171422712309073382271997975209166501474640130304173361 : Rat) / 2071873621263367335147287269023631401834979511083817078989972780756297009)
def q11EdgeS001G014082F00LogP4 : Rat := ((585304167283761452393259175373908400559624628247941301597328183698277825888925769281 : Rat) / 2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121)
def q11EdgeS001G014082F00LogP5 : Rat := ((511949378729527397598261792814186598382573600151656545200272878853420626040144128908106927562735591147601 : Rat) / 3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849)
def q11EdgeS001G014082F00LogP6 : Rat := ((447787972530330736482777114120653995046682618873811503717857796402091252255237046729237012286987218530722389307675293542036321 : Rat) / 4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081)
theorem q11EdgeS001G014082F00LogH6_exact : hsum (q11EdgeS001G014082F00LogY ^ 2) 6 0 = q11EdgeS001G014082F00LogH6 := by
  have hBridge1 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt2 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge6 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge8 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082F00LogH5_exact : hsum (q11EdgeS001G014082F00LogY ^ 2) 5 1 = q11EdgeS001G014082F00LogH5 := by
  have hBridge1 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt2 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge6 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge8 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874672362415163016721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1274836297580635192919569 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH6)) = q11EdgeS001G014082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 5 0 q11EdgeS001G014082F00LogH6 q11EdgeS001G014082F00LogH5 q11EdgeS001G014082F00LogH6_exact hBridge32
theorem q11EdgeS001G014082F00LogH4_exact : hsum (q11EdgeS001G014082F00LogY ^ 2) 4 2 = q11EdgeS001G014082F00LogH4 := by
  have hBridge1 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt2 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge6 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge8 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogH4 = N3.frac (14031071324648723589265748) (126208793460482884099037331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14023199273386987122115259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874672362415163016721 : Int) * (1 : Int) * (14023199273386987122115259 : Int) = (874672362415163016721 : Int) * 1274836297580635192919569 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH5) = N3.frac (874672362415163016721) (14023199273386987122115259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14023199273386987122115259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126208793460482884099037331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14023199273386987122115259 + (874672362415163016721 : Int) * 9) * (126208793460482884099037331 : Int) = (14031071324648723589265748 : Int) * 9 * 14023199273386987122115259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH5)) = N3.frac (14031071324648723589265748) (126208793460482884099037331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126208793460482884099037331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126208793460482884099037331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14031071324648723589265748 : Int) * 126208793460482884099037331 = (14031071324648723589265748 : Int) * 126208793460482884099037331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH5)) = q11EdgeS001G014082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 4 1 q11EdgeS001G014082F00LogH5 q11EdgeS001G014082F00LogH4 q11EdgeS001G014082F00LogH5_exact hBridge32
theorem q11EdgeS001G014082F00LogH3_exact : hsum (q11EdgeS001G014082F00LogY ^ 2) 3 3 = q11EdgeS001G014082F00LogH3 := by
  have hBridge1 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt2 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge6 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge8 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogH3 = N3.frac (160981459109400305984237988231122968880531467436495) (1126268856840967580550393150924170659638941480012373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F00LogH4 = N3.frac (14031071324648723589265748) (126208793460482884099037331) := rfl
  have hInt19 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126208793460482884099037331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160895550977281082935770450132024379948420211430339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874672362415163016721 : Int) * (14031071324648723589265748 : Int) * (160895550977281082935770450132024379948420211430339 : Int) = (12272590302746149781076871299798418873036572308 : Int) * 1274836297580635192919569 * 126208793460482884099037331 := rfl
  have hBridge23 : ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH4) = N3.frac (12272590302746149781076871299798418873036572308) (160895550977281082935770450132024379948420211430339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160895550977281082935770450132024379948420211430339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1126268856840967580550393150924170659638941480012373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160895550977281082935770450132024379948420211430339 + (12272590302746149781076871299798418873036572308 : Int) * 7) * (1126268856840967580550393150924170659638941480012373 : Int) = (160981459109400305984237988231122968880531467436495 : Int) * 7 * 160895550977281082935770450132024379948420211430339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH4)) = N3.frac (160981459109400305984237988231122968880531467436495) (1126268856840967580550393150924170659638941480012373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1126268856840967580550393150924170659638941480012373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1126268856840967580550393150924170659638941480012373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160981459109400305984237988231122968880531467436495 : Int) * 1126268856840967580550393150924170659638941480012373 = (160981459109400305984237988231122968880531467436495 : Int) * 1126268856840967580550393150924170659638941480012373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH4)) = q11EdgeS001G014082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 3 2 q11EdgeS001G014082F00LogH4 q11EdgeS001G014082F00LogH3 q11EdgeS001G014082F00LogH4_exact hBridge32
theorem q11EdgeS001G014082F00LogH2_exact : hsum (q11EdgeS001G014082F00LogY ^ 2) 2 4 = q11EdgeS001G014082F00LogH2 := by
  have hBridge1 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt2 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge6 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge8 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogH2 = N3.frac (1436512449701234858908263892998065867678508941484985037814640608267566991712) (7179042097677567816285350387166882807358204005905426178700255685320569136185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F00LogH3 = N3.frac (160981459109400305984237988231122968880531467436495) (1126268856840967580550393150924170659638941480012373) := rfl
  have hInt19 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1126268856840967580550393150924170659638941480012373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1435808419535513563257070077433376561471640801181085235740051137064113827237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874672362415163016721 : Int) * (160981459109400305984237988231122968880531467436495 : Int) * (1435808419535513563257070077433376561471640801181085235740051137064113827237 : Int) = (140806033144259130238763112937861241373628060779960414917894240690632895 : Int) * 1274836297580635192919569 * 1126268856840967580550393150924170659638941480012373 := rfl
  have hBridge23 : ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH3) = N3.frac (140806033144259130238763112937861241373628060779960414917894240690632895) (1435808419535513563257070077433376561471640801181085235740051137064113827237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1435808419535513563257070077433376561471640801181085235740051137064113827237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7179042097677567816285350387166882807358204005905426178700255685320569136185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1435808419535513563257070077433376561471640801181085235740051137064113827237 + (140806033144259130238763112937861241373628060779960414917894240690632895 : Int) * 5) * (7179042097677567816285350387166882807358204005905426178700255685320569136185 : Int) = (1436512449701234858908263892998065867678508941484985037814640608267566991712 : Int) * 5 * 1435808419535513563257070077433376561471640801181085235740051137064113827237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH3)) = N3.frac (1436512449701234858908263892998065867678508941484985037814640608267566991712) (7179042097677567816285350387166882807358204005905426178700255685320569136185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7179042097677567816285350387166882807358204005905426178700255685320569136185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7179042097677567816285350387166882807358204005905426178700255685320569136185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1436512449701234858908263892998065867678508941484985037814640608267566991712 : Int) * 7179042097677567816285350387166882807358204005905426178700255685320569136185 = (1436512449701234858908263892998065867678508941484985037814640608267566991712 : Int) * 7179042097677567816285350387166882807358204005905426178700255685320569136185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH3)) = q11EdgeS001G014082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 2 3 q11EdgeS001G014082F00LogH3 q11EdgeS001G014082F00LogH2 q11EdgeS001G014082F00LogH3_exact hBridge32
theorem q11EdgeS001G014082F00LogH1_exact : hsum (q11EdgeS001G014082F00LogY ^ 2) 1 5 = q11EdgeS001G014082F00LogH1 := by
  have hBridge1 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt2 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge6 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge8 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogH1 = N3.frac (3051957627064281421544638029274615782258700394956341361793265001021228427845779352715433470895251107) (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F00LogH2 = N3.frac (1436512449701234858908263892998065867678508941484985037814640608267566991712) (7179042097677567816285350387166882807358204005905426178700255685320569136185) := rfl
  have hInt19 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7179042097677567816285350387166882807358204005905426178700255685320569136185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874672362415163016721 : Int) * (1436512449701234858908263892998065867678508941484985037814640608267566991712 : Int) * (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 : Int) = (1256477738018972130533266359791213172327777447130463831686069872839184004782762989566116724416352 : Int) * 1274836297580635192919569 * 7179042097677567816285350387166882807358204005905426178700255685320569136185 := rfl
  have hBridge23 : ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH2) = N3.frac (1256477738018972130533266359791213172327777447130463831686069872839184004782762989566116724416352) (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 + (1256477738018972130533266359791213172327777447130463831686069872839184004782762989566116724416352 : Int) * 3) * (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 : Int) = (3051957627064281421544638029274615782258700394956341361793265001021228427845779352715433470895251107 : Int) * 3 * 9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH2)) = N3.frac (3051957627064281421544638029274615782258700394956341361793265001021228427845779352715433470895251107) (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3051957627064281421544638029274615782258700394956341361793265001021228427845779352715433470895251107 : Int) * 9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 = (3051957627064281421544638029274615782258700394956341361793265001021228427845779352715433470895251107 : Int) * 9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH2)) = q11EdgeS001G014082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 1 4 q11EdgeS001G014082F00LogH2 q11EdgeS001G014082F00LogH1 q11EdgeS001G014082F00LogH2_exact hBridge32
theorem q11EdgeS001G014082F00LogH0_exact : hsum (q11EdgeS001G014082F00LogY ^ 2) 0 6 = q11EdgeS001G014082F00LogH0 := by
  have hBridge1 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt2 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge6 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge8 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F00LogH0 = N3.frac (11670103137683898038812869063984901402322109785711753499524738838132501877482340858121930148605602769711903825267829849221932) (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F00LogH1 = N3.frac (3051957627064281421544638029274615782258700394956341361793265001021228427845779352715433470895251107) (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265) := rfl
  have hInt19 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874672362415163016721 : Int) * (3051957627064281421544638029274615782258700394956341361793265001021228427845779352715433470895251107 : Int) * (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 : Int) = (2669462987655290092171837983455239540706324969017515313017000506986331469289574738036137143262481603174852936174934760147 : Int) * 1274836297580635192919569 * 9152103447978787348242314288744473707259117852527632693884736793445167731522989769177602062512504265 := rfl
  have hBridge23 : ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH1) = N3.frac (2669462987655290092171837983455239540706324969017515313017000506986331469289574738036137143262481603174852936174934760147) (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 + (2669462987655290092171837983455239540706324969017515313017000506986331469289574738036137143262481603174852936174934760147 : Int) * 1) * (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 : Int) = (11670103137683898038812869063984901402322109785711753499524738838132501877482340858121930148605602769711903825267829849221932 : Int) * 1 * 11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH1)) = N3.frac (11670103137683898038812869063984901402322109785711753499524738838132501877482340858121930148605602769711903825267829849221932) (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11670103137683898038812869063984901402322109785711753499524738838132501877482340858121930148605602769711903825267829849221932 : Int) * 11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 = (11670103137683898038812869063984901402322109785711753499524738838132501877482340858121930148605602769711903825267829849221932 : Int) * 11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F00LogY ^ 2) * q11EdgeS001G014082F00LogH1)) = q11EdgeS001G014082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 0 5 q11EdgeS001G014082F00LogH1 q11EdgeS001G014082F00LogH0 q11EdgeS001G014082F00LogH1_exact hBridge32
theorem q11EdgeS001G014082F00LogP0_exact : (q11EdgeS001G014082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F00LogP0 := by
  have hBridge1 : q11EdgeS001G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082F00LogP1_exact : (q11EdgeS001G014082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F00LogP1 := by
  have hBridge1 : q11EdgeS001G014082F00LogP1 = N3.frac (874672362415163016721) (1274836297580635192919569) := rfl
  have hBridge2 : q11EdgeS001G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt4 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge8 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge10 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (874672362415163016721 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1 * 1274836297580635192919569 := rfl
  have hBridge15 : (q11EdgeS001G014082F00LogP0 * (q11EdgeS001G014082F00LogY ^ 2)) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (874672362415163016721 : Int) * 1274836297580635192919569 = (874672362415163016721 : Int) * 1274836297580635192919569 := rfl
  have hBridge19 : (q11EdgeS001G014082F00LogP0 * (q11EdgeS001G014082F00LogY ^ 2)) = q11EdgeS001G014082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 0 q11EdgeS001G014082F00LogP0 q11EdgeS001G014082F00LogP1 q11EdgeS001G014082F00LogP0_exact hBridge19
theorem q11EdgeS001G014082F00LogP2_exact : (q11EdgeS001G014082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F00LogP2 := by
  have hBridge1 : q11EdgeS001G014082F00LogP2 = N3.frac (765051741572922277073165460456881325591841) (1625207585629101847836065152848731110590103145761) := rfl
  have hBridge2 : q11EdgeS001G014082F00LogP1 = N3.frac (874672362415163016721) (1274836297580635192919569) := rfl
  have hBridge3 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt4 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge8 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge10 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge9.trans hBridge8
  have hInt11 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1625207585629101847836065152848731110590103145761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874672362415163016721 : Int) * (874672362415163016721 : Int) * (1625207585629101847836065152848731110590103145761 : Int) = (765051741572922277073165460456881325591841 : Int) * 1274836297580635192919569 * 1274836297580635192919569 := rfl
  have hBridge15 : (q11EdgeS001G014082F00LogP1 * (q11EdgeS001G014082F00LogY ^ 2)) = N3.frac (765051741572922277073165460456881325591841) (1625207585629101847836065152848731110590103145761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1625207585629101847836065152848731110590103145761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1625207585629101847836065152848731110590103145761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (765051741572922277073165460456881325591841 : Int) * 1625207585629101847836065152848731110590103145761 = (765051741572922277073165460456881325591841 : Int) * 1625207585629101847836065152848731110590103145761 := rfl
  have hBridge19 : (q11EdgeS001G014082F00LogP1 * (q11EdgeS001G014082F00LogY ^ 2)) = q11EdgeS001G014082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 1 q11EdgeS001G014082F00LogP1 q11EdgeS001G014082F00LogP2 q11EdgeS001G014082F00LogP1_exact hBridge19
theorem q11EdgeS001G014082F00LogP3_exact : (q11EdgeS001G014082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F00LogP3 := by
  have hBridge1 : q11EdgeS001G014082F00LogP3 = N3.frac (669169614171422712309073382271997975209166501474640130304173361) (2071873621263367335147287269023631401834979511083817078989972780756297009) := rfl
  have hBridge2 : q11EdgeS001G014082F00LogP2 = N3.frac (765051741572922277073165460456881325591841) (1625207585629101847836065152848731110590103145761) := rfl
  have hBridge3 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt4 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge8 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge10 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge9.trans hBridge8
  have hInt11 : (1625207585629101847836065152848731110590103145761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2071873621263367335147287269023631401834979511083817078989972780756297009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (765051741572922277073165460456881325591841 : Int) * (874672362415163016721 : Int) * (2071873621263367335147287269023631401834979511083817078989972780756297009 : Int) = (669169614171422712309073382271997975209166501474640130304173361 : Int) * 1625207585629101847836065152848731110590103145761 * 1274836297580635192919569 := rfl
  have hBridge15 : (q11EdgeS001G014082F00LogP2 * (q11EdgeS001G014082F00LogY ^ 2)) = N3.frac (669169614171422712309073382271997975209166501474640130304173361) (2071873621263367335147287269023631401834979511083817078989972780756297009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2071873621263367335147287269023631401834979511083817078989972780756297009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2071873621263367335147287269023631401834979511083817078989972780756297009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (669169614171422712309073382271997975209166501474640130304173361 : Int) * 2071873621263367335147287269023631401834979511083817078989972780756297009 = (669169614171422712309073382271997975209166501474640130304173361 : Int) * 2071873621263367335147287269023631401834979511083817078989972780756297009 := rfl
  have hBridge19 : (q11EdgeS001G014082F00LogP2 * (q11EdgeS001G014082F00LogY ^ 2)) = q11EdgeS001G014082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 2 q11EdgeS001G014082F00LogP2 q11EdgeS001G014082F00LogP3 q11EdgeS001G014082F00LogP2_exact hBridge19
theorem q11EdgeS001G014082F00LogP4_exact : (q11EdgeS001G014082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F00LogP4 := by
  have hBridge1 : q11EdgeS001G014082F00LogP4 = N3.frac (585304167283761452393259175373908400559624628247941301597328183698277825888925769281) (2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121) := rfl
  have hBridge2 : q11EdgeS001G014082F00LogP3 = N3.frac (669169614171422712309073382271997975209166501474640130304173361) (2071873621263367335147287269023631401834979511083817078989972780756297009) := rfl
  have hBridge3 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt4 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge8 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge10 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge9.trans hBridge8
  have hInt11 : (2071873621263367335147287269023631401834979511083817078989972780756297009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (669169614171422712309073382271997975209166501474640130304173361 : Int) * (874672362415163016721 : Int) * (2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121 : Int) = (585304167283761452393259175373908400559624628247941301597328183698277825888925769281 : Int) * 2071873621263367335147287269023631401834979511083817078989972780756297009 * 1274836297580635192919569 := rfl
  have hBridge15 : (q11EdgeS001G014082F00LogP3 * (q11EdgeS001G014082F00LogY ^ 2)) = N3.frac (585304167283761452393259175373908400559624628247941301597328183698277825888925769281) (2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (585304167283761452393259175373908400559624628247941301597328183698277825888925769281 : Int) * 2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121 = (585304167283761452393259175373908400559624628247941301597328183698277825888925769281 : Int) * 2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121 := rfl
  have hBridge19 : (q11EdgeS001G014082F00LogP3 * (q11EdgeS001G014082F00LogY ^ 2)) = q11EdgeS001G014082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 3 q11EdgeS001G014082F00LogP3 q11EdgeS001G014082F00LogP4 q11EdgeS001G014082F00LogP3_exact hBridge19
theorem q11EdgeS001G014082F00LogP5_exact : (q11EdgeS001G014082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F00LogP5 := by
  have hBridge1 : q11EdgeS001G014082F00LogP5 = N3.frac (511949378729527397598261792814186598382573600151656545200272878853420626040144128908106927562735591147601) (3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849) := rfl
  have hBridge2 : q11EdgeS001G014082F00LogP4 = N3.frac (585304167283761452393259175373908400559624628247941301597328183698277825888925769281) (2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121) := rfl
  have hBridge3 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt4 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge8 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge10 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge9.trans hBridge8
  have hInt11 : (2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585304167283761452393259175373908400559624628247941301597328183698277825888925769281 : Int) * (874672362415163016721 : Int) * (3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849 : Int) = (511949378729527397598261792814186598382573600151656545200272878853420626040144128908106927562735591147601 : Int) * 2641299696386374415077146980878635990550971963211438006893141931730207137524672372057028012269121 * 1274836297580635192919569 := rfl
  have hBridge15 : (q11EdgeS001G014082F00LogP4 * (q11EdgeS001G014082F00LogY ^ 2)) = N3.frac (511949378729527397598261792814186598382573600151656545200272878853420626040144128908106927562735591147601) (3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (511949378729527397598261792814186598382573600151656545200272878853420626040144128908106927562735591147601 : Int) * 3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849 = (511949378729527397598261792814186598382573600151656545200272878853420626040144128908106927562735591147601 : Int) * 3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849 := rfl
  have hBridge19 : (q11EdgeS001G014082F00LogP4 * (q11EdgeS001G014082F00LogY ^ 2)) = q11EdgeS001G014082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 4 q11EdgeS001G014082F00LogP4 q11EdgeS001G014082F00LogP5 q11EdgeS001G014082F00LogP4_exact hBridge19
theorem q11EdgeS001G014082F00LogP6_exact : (q11EdgeS001G014082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F00LogP6 := by
  have hBridge1 : q11EdgeS001G014082F00LogP6 = N3.frac (447787972530330736482777114120653995046682618873811503717857796402091252255237046729237012286987218530722389307675293542036321) (4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081) := rfl
  have hBridge2 : q11EdgeS001G014082F00LogP5 = N3.frac (511949378729527397598261792814186598382573600151656545200272878853420626040144128908106927562735591147601) (3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849) := rfl
  have hBridge3 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hInt4 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge8 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge10 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge9.trans hBridge8
  have hInt11 : (3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (511949378729527397598261792814186598382573600151656545200272878853420626040144128908106927562735591147601 : Int) * (874672362415163016721 : Int) * (4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081 : Int) = (447787972530330736482777114120653995046682618873811503717857796402091252255237046729237012286987218530722389307675293542036321 : Int) * 3367224725742061399342192561616578979157692196462550067593570515909239695819062419447011258719290126438305619720535328849 * 1274836297580635192919569 := rfl
  have hBridge15 : (q11EdgeS001G014082F00LogP5 * (q11EdgeS001G014082F00LogY ^ 2)) = N3.frac (447787972530330736482777114120653995046682618873811503717857796402091252255237046729237012286987218530722389307675293542036321) (4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (447787972530330736482777114120653995046682618873811503717857796402091252255237046729237012286987218530722389307675293542036321 : Int) * 4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081 = (447787972530330736482777114120653995046682618873811503717857796402091252255237046729237012286987218530722389307675293542036321 : Int) * 4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081 := rfl
  have hBridge19 : (q11EdgeS001G014082F00LogP5 * (q11EdgeS001G014082F00LogY ^ 2)) = q11EdgeS001G014082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00LogY ^ 2) 5 q11EdgeS001G014082F00LogP5 q11EdgeS001G014082F00LogP6 q11EdgeS001G014082F00LogP5_exact hBridge19
def q11EdgeS001G014082F00LogPositive : QI := ⟨((585995927131 : Rat) / 274877906944), ((1171991854263 : Rat) / 549755813888)⟩
theorem q11EdgeS001G014082F00LogPositive_exact : logPos q11EdgeS001G014082F00LogArgument q11EdgeS001G014082F00LogK = q11EdgeS001G014082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082F00LogArgument q11EdgeS001G014082F00LogK q11EdgeS001G014082F00LogDown q11EdgeS001G014082F00LogUp q11EdgeS001G014082F00LogY q11EdgeS001G014082F00LogH0 q11EdgeS001G014082F00LogP6 q11EdgeS001G014082F00LogPositive
    q11EdgeS001G014082F00LogDown_exact q11EdgeS001G014082F00LogUp_exact q11EdgeS001G014082F00LogY_exact q11EdgeS001G014082F00LogH0_exact q11EdgeS001G014082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F00LogDown = N3.frac (579330674199) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082F00LogUp = N3.frac (1158661348399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082F00LogY = N3.frac (29574860311) (1129086488087) := rfl
  have hBridge7 : q11EdgeS001G014082F00LogH0 = N3.frac (11670103137683898038812869063984901402322109785711753499524738838132501877482340858121930148605602769711903825267829849221932) (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785) := rfl
  have hBridge8 : q11EdgeS001G014082F00LogP6 = N3.frac (447787972530330736482777114120653995046682618873811503717857796402091252255237046729237012286987218530722389307675293542036321) (4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (579330674199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579330674198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1129086488087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129086488086 rfl
  have hInt15 : (0 : Int) * 1129086488087 ≤ (29574860311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29574860311 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G014082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29574860311 : Int) * (11670103137683898038812869063984901402322109785711753499524738838132501877482340858121930148605602769711903825267829849221932 : Int) * (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 : Int) = (345141670111964084571857458836486779986784407939231253459309556026525183135485467248243953950710173346184257346162619952854830937540852 : Int) * 1129086488087 * 11667433674696242748720697226001446162781403460742735984211721837625515546013051283383894011462340288108728972331654914461785 := rfl
  have hBridge21 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0) = N3.frac (345141670111964084571857458836486779986784407939231253459309556026525183135485467248243953950710173346184257346162619952854830937540852) (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (345141670111964084571857458836486779986784407939231253459309556026525183135485467248243953950710173346184257346162619952854830937540852 : Int) * (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 : Int) = (690283340223928169143714917672973559973568815878462506918619112053050366270970934496487907901420346692368514692325239905709661875081704 : Int) * 1 * 13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) = N3.frac (690283340223928169143714917672973559973568815878462506918619112053050366270970934496487907901420346692368514692325239905709661875081704) (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4846784745485502580855458048890015900790530228508630255502500086251356239108494082869532163207492834464991132054617710567393910634824105628654811423397637047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29574860311 : Int) * (447787972530330736482777114120653995046682618873811503717857796402091252255237046729237012286987218530722389307675293542036321 : Int) * (4846784745485502580855458048890015900790530228508630255502500086251356239108494082869532163207492834464991132054617710567393910634824105628654811423397637047 : Int) = (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831 : Int) * 1129086488087 * 4292660302486979309718823638020968190244347336443700349403081472225791219480832407919755163803248113278376728036266195427394709582815205822346081 := rfl
  have hBridge31 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) = N3.frac (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831) (4846784745485502580855458048890015900790530228508630255502500086251356239108494082869532163207492834464991132054617710567393910634824105628654811423397637047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1129086488087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29574860311 : Int) * (29574860311 : Int) * (1274836297580635192919569 : Int) = (874672362415163016721 : Int) * 1129086488087 * 1129086488087 := rfl
  have hBridge36 : (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) = N3.frac (874672362415163016721) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G014082F00LogY ^ 2) = (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogY) := pow_two q11EdgeS001G014082F00LogY
  have hBridge38 : (q11EdgeS001G014082F00LogY ^ 2) = N3.frac (874672362415163016721) (1274836297580635192919569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1274836297580635192919569 - (874672362415163016721 : Int) * 1) * (1274836297580635192919569 : Int) = (1273961625218220029902848 : Int) * 1 * 1274836297580635192919569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2)) = N3.frac (1273961625218220029902848) (1274836297580635192919569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4846784745485502580855458048890015900790530228508630255502500086251356239108494082869532163207492834464991132054617710567393910634824105628654811423397637047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1274836297580635192919569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4843459339179220785975481279934282164856229327651736408082373523177409060430139943352024018673333407554961857853019198355860280077622441839223651303449165824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1273961625218220029902848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831 : Int) * 1274836297580635192919569 * (4843459339179220785975481279934282164856229327651736408082373523177409060430139943352024018673333407554961857853019198355860280077622441839223651303449165824 : Int) = (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831 : Int) * 4846784745485502580855458048890015900790530228508630255502500086251356239108494082869532163207492834464991132054617710567393910634824105628654811423397637047 * (1273961625218220029902848 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))) = N3.frac (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831) (4843459339179220785975481279934282164856229327651736408082373523177409060430139943352024018673333407554961857853019198355860280077622441839223651303449165824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4843459339179220785975481279934282164856229327651736408082373523177409060430139943352024018673333407554961857853019198355860280077622441839223651303449165824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831 : Int) * (2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912 : Int) = (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831 : Int) * 1 * 4843459339179220785975481279934282164856229327651736408082373523177409060430139943352024018673333407554961857853019198355860280077622441839223651303449165824 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2)))) = N3.frac (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831) (2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G014082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G014082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G014082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G014082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1158661348399 : Int) * 549755813888 - (579330674199 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G014082F00LogUp - q11EdgeS001G014082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158661348398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (579330674199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1158661348398 : Int) = (1 : Int) * 1099511627776 * (579330674199 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G014082F00LogUp - q11EdgeS001G014082F00LogDown) / q11EdgeS001G014082F00LogDown) = N3.frac (1) (1158661348398) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((690283340223928169143714917672973559973568815878462506918619112053050366270970934496487907901420346692368514692325239905709661875081704 : Int) * 2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912 - (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831 : Int) * 13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295) * (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) = (48855249220707613627718304516122120143363815231165913751449053545943374663607898627475139272224045885486370382506708188928154288672668935770210197244673688009 : Int) * 13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 * 2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) = N3.frac (48855249220707613627718304516122120143363815231165913751449053545943374663607898627475139272224045885486370382506708188928154288672668935770210197244673688009) (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G014082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((48855249220707613627718304516122120143363815231165913751449053545943374663607898627475139272224045885486370382506708188928154288672668935770210197244673688009 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120) * (88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 : Int) = (189557617294411370410392224724989559797793713742372362491216495201224611134081645792104985975738592980708348429152270618453284258318008607152444788408868766227595650497961337 : Int) * 932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) + ((q11EdgeS001G014082F00LogK : Rat) * L2.lo)) = N3.frac (189557617294411370410392224724989559797793713742372362491216495201224611134081645792104985975738592980708348429152270618453284258318008607152444788408868766227595650497961337) (88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((690283340223928169143714917672973559973568815878462506918619112053050366270970934496487907901420346692368514692325239905709661875081704 : Int) * 2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912 + (13243266736530436742107884607466047503469724377144627358600501484754127173723699375209364077998637631088545325694656806651644600063355831 : Int) * 13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295) * (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) = (48855249220707613637915619903250556434786886378914770329120741316344737729730284770735817195991294404397580722565659164866334189457554676891976539293457677879 : Int) * 13173541712750781921647091642956015789518056961363043745009454488703919406910698328222949106820644319158816562579256839190451213419255295 * 2421729669589610392987740639967141082428114663825868204041186761588704530215069971676012009336666703777480928926509599177930140038811220919611825651724582912 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) = N3.frac (48855249220707613637915619903250556434786886378914770329120741316344737729730284770735817195991294404397580722565659164866334189457554676891976539293457677879) (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158661348398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((48855249220707613637915619903250556434786886378914770329120741316344737729730284770735817195991294404397580722565659164866334189457554676891976539293457677879 : Int) * 1158661348398 + (1 : Int) * 932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120) * (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) = (48855249221512305987480155861322055713862598330309467918461461792331695528696097894713789330565366442946445830312294590520962392583703214877672081746077515319 : Int) * 932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 * 1158661348398 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) + ((q11EdgeS001G014082F00LogUp - q11EdgeS001G014082F00LogDown) / q11EdgeS001G014082F00LogDown)) = N3.frac (48855249221512305987480155861322055713862598330309467918461461792331695528696097894713789330565366442946445830312294590520962392583703214877672081746077515319) (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G014082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((48855249221512305987480155861322055713862598330309467918461461792331695528696097894713789330565366442946445830312294590520962392583703214877672081746077515319 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120) * (88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 : Int) = (189557617294488111854270298332775350772830298933937456687270656338148133953672764602460516122407954703153442472749438248120165683872394065732268396449318937457163336448025223 : Int) * 932365922792000001300280146387349316734824145572959258555856903211651244132801939095264623594616680954330157636706195683503103914942320054050552875913964421120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) + ((q11EdgeS001G014082F00LogUp - q11EdgeS001G014082F00LogDown) / q11EdgeS001G014082F00LogDown)) + ((q11EdgeS001G014082F00LogK : Rat) * L2.hi)) = N3.frac (189557617294488111854270298332775350772830298933937456687270656338148133953672764602460516122407954703153442472749438248120165683872394065732268396449318937457163336448025223) (88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343983708524 : Int) * 88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 ≤ (189557617294411370410392224724989559797793713742372362491216495201224611134081645792104985975738592980708348429152270618453284258318008607152444788408868766227595650497961337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21241062588686779488072367486525326495391253931937810615517667665352757790235203785157777314371429227781354889918957672504521643860880409251254818955420569751054614383296512 rfl
  have hInt114 : (189557617294411370410392224724989559797793713742372362491216495201224611134081645792104985975738592980708348429152270618453284258318008607152444788408868766227595650497961337 : Int) * 1099511627776 < ((2343983708524 : Int)+1) * 88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67676280817227527276557010487732077520609889101372055198296200209903899250628018250752316335933048554881051806086500747629365066777387112993251337576291430248945385616703487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) + ((q11EdgeS001G014082F00LogK : Rat) * L2.lo))) = N3.frac (2343983708524) 1099511627776 := root129_rdn_cert (2343983708524 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343983708526 : Int)-1) * 88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 < (189557617294488111854270298332775350772830298933937456687270656338148133953672764602460516122407954703153442472749438248120165683872394065732268396449318937457163336448025223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16701829059033735295143011598433887609623615464908732718685191983008326676393578597117615976619418106042639112081844101252353711668693394515518082863598329475362961435394047 rfl
  have hInt118 : (189557617294488111854270298332775350772830298933937456687270656338148133953672764602460516122407954703153442472749438248120165683872394065732268396449318937457163336448025223 : Int) * 1099511627776 ≤ (2343983708526 : Int) * 88917343405914306764629377974257404016001143033309865813813867875256657040863222035910093650304477782662406696005458420133886710638267522244506156531712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72215514346880571469486366375823516406377527568401133095128675892248330364469643438792477673685059676619767583923614318881532998969574127728988073668113670524637038564605952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) + ((q11EdgeS001G014082F00LogUp - q11EdgeS001G014082F00LogDown) / q11EdgeS001G014082F00LogDown)) + ((q11EdgeS001G014082F00LogK : Rat) * L2.hi))) = N3.frac (2343983708526) 1099511627776 := root129_rup_cert (2343983708526 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G014082F00LogPositive.lo = N3.frac (585995927131) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G014082F00LogPositive.hi = N3.frac (1171991854263) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343983708524 : Int) * 274877906944 = (585995927131 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) + ((q11EdgeS001G014082F00LogK : Rat) * L2.lo))) = q11EdgeS001G014082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343983708526 : Int) * 549755813888 = (1171991854263 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082F00LogY * q11EdgeS001G014082F00LogP6) / ((1 : Rat) - (q11EdgeS001G014082F00LogY ^ 2))))) + ((q11EdgeS001G014082F00LogUp - q11EdgeS001G014082F00LogDown) / q11EdgeS001G014082F00LogDown)) + ((q11EdgeS001G014082F00LogK : Rat) * L2.hi))) = q11EdgeS001G014082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G014082F00LogValue : QI := ⟨((585995927131 : Rat) / 274877906944), ((1171991854263 : Rat) / 549755813888)⟩
theorem q11EdgeS001G014082F00LogValue_exact : logI q11EdgeS001G014082F00LogArgument = q11EdgeS001G014082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082F00LogArgument q11EdgeS001G014082F00LogK q11EdgeS001G014082F00LogPositive q11EdgeS001G014082F00LogValue q11EdgeS001G014082F00LogK_exact q11EdgeS001G014082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F00LogArgument = N3.frac (1321858148535899704762038270088396192521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (1321858148535899704762038270088396192521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321858148535899704762038270088396192520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F00LogPositive.lo = N3.frac (585995927131) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G014082F00LogPositive.hi = N3.frac (1171991854263) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G014082F00LogValue.lo = N3.frac (585995927131) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G014082F00LogValue.hi = N3.frac (1171991854263) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585995927131 : Int) * 274877906944 = (585995927131 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G014082F00LogPositive.lo = q11EdgeS001G014082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1171991854263 : Int) * 549755813888 = (1171991854263 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G014082F00LogPositive.hi = q11EdgeS001G014082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082F00AtanMagnitude : Rat := ((12112549690838863487 : Rat) / 399083452500000000)
def q11EdgeS001G014082F00AtanReduced : Rat := ((399083452500000000 : Rat) / 12112549690838863487)
def q11EdgeS001G014082F00AtanRatio : Rat := ((399083452500000000 : Rat) / 12112549690838863487)
def q11EdgeS001G014082F00AtanDown : Rat := ((36226633341 : Rat) / 1099511627776)
def q11EdgeS001G014082F00AtanUp : Rat := ((18113316671 : Rat) / 549755813888)
def q11EdgeS001G014082F00AtanIndex : Nat := 0
theorem q11EdgeS001G014082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082F00AtanArgument = q11EdgeS001G014082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082F00AtanArgument = N3.frac (12112549690838863487) (399083452500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt5 : (0 : Int) * 399083452500000000 ≤ (12112549690838863487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12112549690838863487 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082F00AtanMagnitude = N3.frac (12112549690838863487) (399083452500000000) := rfl
  have hInt8 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12112549690838863487 : Int) * 399083452500000000 = (12112549690838863487 : Int) * 399083452500000000 := rfl
  have hBridge11 : q11EdgeS001G014082F00AtanArgument = q11EdgeS001G014082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082F00AtanMagnitude = q11EdgeS001G014082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G014082F00AtanMagnitude = N3.frac (12112549690838863487) (399083452500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt5 : (1 : Int) * 399083452500000000 < (12112549690838863487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11713466238338863486 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399083452500000000 * (12112549690838863487 : Int) = (399083452500000000 : Int) * 1 * (12112549690838863487 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082F00AtanMagnitude) = N3.frac (399083452500000000) (12112549690838863487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082F00AtanReduced = N3.frac (399083452500000000) (12112549690838863487) := rfl
  have hInt14 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399083452500000000 : Int) * 12112549690838863487 = (399083452500000000 : Int) * 12112549690838863487 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082F00AtanMagnitude) = q11EdgeS001G014082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082F00AtanIndex_exact : atIdx q11EdgeS001G014082F00AtanReduced = q11EdgeS001G014082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G014082F00AtanReduced = N3.frac (399083452500000000) (12112549690838863487) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12112549690838863487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12112549690838863486 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399083452500000000 : Int) * 8 < (1 : Int) * 12112549690838863487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8919882070838863486 rfl
  have hBridge13 : q11EdgeS001G014082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082F00AtanIndex]
theorem q11EdgeS001G014082F00AtanRatio_exact : (q11EdgeS001G014082F00AtanReduced - (q11EdgeS001G014082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082F00AtanReduced * ((q11EdgeS001G014082F00AtanIndex : Rat) / 4)) = q11EdgeS001G014082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G014082F00AtanReduced = N3.frac (399083452500000000) (12112549690838863487) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399083452500000000 : Int) * 1 - (0 : Int) * 12112549690838863487) * (12112549690838863487 : Int) = (399083452500000000 : Int) * 12112549690838863487 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082F00AtanReduced - ((q11EdgeS001G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (399083452500000000) (12112549690838863487) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399083452500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12112549690838863487 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082F00AtanReduced * ((q11EdgeS001G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082F00AtanReduced * ((q11EdgeS001G014082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399083452500000000 : Int) * 1 * (12112549690838863487 : Int) = (399083452500000000 : Int) * 12112549690838863487 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F00AtanReduced - ((q11EdgeS001G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F00AtanReduced * ((q11EdgeS001G014082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399083452500000000) (12112549690838863487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082F00AtanRatio = N3.frac (399083452500000000) (12112549690838863487) := rfl
  have hInt35 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12112549690838863487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399083452500000000 : Int) * 12112549690838863487 = (399083452500000000 : Int) * 12112549690838863487 := rfl
  have hBridge38 : ((q11EdgeS001G014082F00AtanReduced - ((q11EdgeS001G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F00AtanReduced * ((q11EdgeS001G014082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082F00AtanDown_exact : rdn q11EdgeS001G014082F00AtanRatio = q11EdgeS001G014082F00AtanDown := by
  have hBridge1 : q11EdgeS001G014082F00AtanRatio = N3.frac (399083452500000000) (12112549690838863487) := rfl
  have hInt2 : 0 < (12112549690838863487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36226633341 : Int) * 12112549690838863487 ≤ (399083452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2078562383298279933 rfl
  have hInt4 : (399083452500000000 : Int) * 1099511627776 < ((36226633341 : Int)+1) * 12112549690838863487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10033987307540583553 rfl
  have hBridge5 : (rdn q11EdgeS001G014082F00AtanRatio) = N3.frac (36226633341) 1099511627776 := root129_rdn_cert (36226633341 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36226633341 : Int) * 1099511627776 = (36226633341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082F00AtanRatio) = q11EdgeS001G014082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082F00AtanUp_exact : rup q11EdgeS001G014082F00AtanRatio = q11EdgeS001G014082F00AtanUp := by
  have hBridge1 : q11EdgeS001G014082F00AtanRatio = N3.frac (399083452500000000) (12112549690838863487) := rfl
  have hInt2 : 0 < (12112549690838863487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36226633342 : Int)-1) * 12112549690838863487 < (399083452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2078562383298279932 rfl
  have hInt4 : (399083452500000000 : Int) * 1099511627776 ≤ (36226633342 : Int) * 12112549690838863487 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10033987307540583554 rfl
  have hBridge5 : (rup q11EdgeS001G014082F00AtanRatio) = N3.frac (36226633342) 1099511627776 := root129_rup_cert (36226633342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F00AtanUp = N3.frac (18113316671) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36226633342 : Int) * 549755813888 = (18113316671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082F00AtanRatio) = q11EdgeS001G014082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082F00AtanH0 : Rat := ((993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G014082F00AtanH1 : Rat := ((821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G014082F00AtanH2 : Rat := ((135941821362111498046945935932845930447698307960954138891211997906697960277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G014082F00AtanH3 : Rat := ((16062956192627488927756798591506518582344212131895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G014082F00AtanH4 : Rat := ((13286372695091911646367407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G014082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F00AtanP1 : Rat := ((1312368963223252822281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G014082F00AtanP2 : Rat := ((1722312295631675518777320351862431770042961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G014082F00AtanP3 : Rat := ((2260309201764802511379318525320346279637283060337332431868014041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G014082F00AtanP4 : Rat := ((2966359643684052050280378379355381568720723452593613278008076017178056762543785647521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G014082F00AtanP5 : Rat := ((3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G014082F00AtanP6 : Rat := ((5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G014082F00AtanH6_exact : hsum (-q11EdgeS001G014082F00AtanDown ^ 2) 6 0 = q11EdgeS001G014082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge8 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (-1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082F00AtanH5_exact : hsum (-q11EdgeS001G014082F00AtanDown ^ 2) 5 1 = q11EdgeS001G014082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge8 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (-1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1312368963223252822281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH6)) = q11EdgeS001G014082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F00AtanDown ^ 2) 5 0 q11EdgeS001G014082F00AtanH6 q11EdgeS001G014082F00AtanH5 q11EdgeS001G014082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_604195e3f04a1537 : q11EdgeS001G014082F00AtanH4 = N3.frac (13286372695091911646367407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanH4_exact : hsum (-q11EdgeS001G014082F00AtanDown ^ 2) 4 2 = q11EdgeS001G014082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge8 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (-1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F00AtanH4 = N3.frac (13286372695091911646367407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_604195e3f04a1537
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1312368963223252822281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1312368963223252822281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH5) = N3.frac (-1312368963223252822281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1312368963223252822281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286372695091911646367407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH5)) = N3.frac (13286372695091911646367407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286372695091911646367407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286372695091911646367407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH5)) = q11EdgeS001G014082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F00AtanDown ^ 2) 4 1 q11EdgeS001G014082F00AtanH5 q11EdgeS001G014082F00AtanH4 q11EdgeS001G014082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f59237dfe10bc18 : q11EdgeS001G014082F00AtanH3 = N3.frac (16062956192627488927756798591506518582344212131895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanH3_exact : hsum (-q11EdgeS001G014082F00AtanDown ^ 2) 3 3 = q11EdgeS001G014082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge8 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (-1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F00AtanH3 = N3.frac (16062956192627488927756798591506518582344212131895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f59237dfe10bc18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F00AtanH4 = N3.frac (13286372695091911646367407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_604195e3f04a1537
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1312368963223252822281 : Int) * (13286372695091911646367407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1937402573206167497676366910370661981577977263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH4) = N3.frac (-1937402573206167497676366910370661981577977263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1937402573206167497676366910370661981577977263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16062956192627488927756798591506518582344212131895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH4)) = N3.frac (16062956192627488927756798591506518582344212131895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16062956192627488927756798591506518582344212131895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16062956192627488927756798591506518582344212131895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH4)) = q11EdgeS001G014082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F00AtanDown ^ 2) 3 2 q11EdgeS001G014082F00AtanH4 q11EdgeS001G014082F00AtanH3 q11EdgeS001G014082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5da236d71ecea2f : q11EdgeS001G014082F00AtanH2 = N3.frac (135941821362111498046945935932845930447698307960954138891211997906697960277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanH2_exact : hsum (-q11EdgeS001G014082F00AtanDown ^ 2) 2 4 = q11EdgeS001G014082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge8 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (-1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F00AtanH2 = N3.frac (135941821362111498046945935932845930447698307960954138891211997906697960277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5da236d71ecea2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F00AtanH3 = N3.frac (16062956192627488927756798591506518582344212131895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f59237dfe10bc18
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1312368963223252822281 : Int) * (16062956192627488927756798591506518582344212131895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-21080525164819066193594324871759054203590419693704176830335918566752495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH3) = N3.frac (-21080525164819066193594324871759054203590419693704176830335918566752495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-21080525164819066193594324871759054203590419693704176830335918566752495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135941821362111498046945935932845930447698307960954138891211997906697960277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH3)) = N3.frac (135941821362111498046945935932845930447698307960954138891211997906697960277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135941821362111498046945935932845930447698307960954138891211997906697960277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135941821362111498046945935932845930447698307960954138891211997906697960277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH3)) = q11EdgeS001G014082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F00AtanDown ^ 2) 2 3 q11EdgeS001G014082F00AtanH3 q11EdgeS001G014082F00AtanH2 q11EdgeS001G014082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5bf8f077759e826 : q11EdgeS001G014082F00AtanH1 = N3.frac (821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanH1_exact : hsum (-q11EdgeS001G014082F00AtanDown ^ 2) 1 5 = q11EdgeS001G014082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge8 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (-1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F00AtanH1 = N3.frac (821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5bf8f077759e826
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F00AtanH2 = N3.frac (135941821362111498046945935932845930447698307960954138891211997906697960277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5da236d71ecea2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1312368963223252822281 : Int) * (135941821362111498046945935932845930447698307960954138891211997906697960277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-178405827159674909467357890877634951010046818616366104859929161363042515444300666496266278531837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH2) = N3.frac (-178405827159674909467357890877634951010046818616366104859929161363042515444300666496266278531837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-178405827159674909467357890877634951010046818616366104859929161363042515444300666496266278531837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH2)) = N3.frac (821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH2)) = q11EdgeS001G014082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F00AtanDown ^ 2) 1 4 q11EdgeS001G014082F00AtanH2 q11EdgeS001G014082F00AtanH1 q11EdgeS001G014082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2a13481edac13fe1 : q11EdgeS001G014082F00AtanH0 = N3.frac (993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanH0_exact : hsum (-q11EdgeS001G014082F00AtanDown ^ 2) 0 6 = q11EdgeS001G014082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge8 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (-1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F00AtanH0 = N3.frac (993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a13481edac13fe1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F00AtanH1 = N3.frac (821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5bf8f077759e826
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1312368963223252822281 : Int) * (821819791348071356993681283202644659269011100651462218115031231527465466879213709759351604634986249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-359510262509272788884213259754726974767052164940808810081886816645311295711183451526604344988375378728918849307625271323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH1) = N3.frac (-359510262509272788884213259754726974767052164940808810081886816645311295711183451526604344988375378728918849307625271323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-359510262509272788884213259754726974767052164940808810081886816645311295711183451526604344988375378728918849307625271323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH1)) = N3.frac (993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F00AtanDown ^ 2)) * q11EdgeS001G014082F00AtanH1)) = q11EdgeS001G014082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F00AtanDown ^ 2) 0 5 q11EdgeS001G014082F00AtanH1 q11EdgeS001G014082F00AtanH0 q11EdgeS001G014082F00AtanH1_exact hBridge33
theorem q11EdgeS001G014082F00AtanP0_exact : (q11EdgeS001G014082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5c2920cece091e63 : q11EdgeS001G014082F00AtanP1 = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanP1_exact : (q11EdgeS001G014082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G014082F00AtanP1 = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5c2920cece091e63
  have hBridge2 : q11EdgeS001G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge10 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1312368963223252822281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F00AtanP0 * (q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1312368963223252822281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1312368963223252822281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F00AtanP0 * (q11EdgeS001G014082F00AtanDown ^ 2)) = q11EdgeS001G014082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00AtanDown ^ 2) 0 q11EdgeS001G014082F00AtanP0 q11EdgeS001G014082F00AtanP1 q11EdgeS001G014082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08eb0ae01178bab8 : q11EdgeS001G014082F00AtanP2 = N3.frac (1722312295631675518777320351862431770042961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanP2_exact : (q11EdgeS001G014082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G014082F00AtanP2 = N3.frac (1722312295631675518777320351862431770042961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08eb0ae01178bab8
  have hBridge2 : q11EdgeS001G014082F00AtanP1 = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5c2920cece091e63
  have hBridge3 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge10 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1312368963223252822281 : Int) * (1312368963223252822281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1722312295631675518777320351862431770042961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F00AtanP1 * (q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (1722312295631675518777320351862431770042961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1722312295631675518777320351862431770042961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1722312295631675518777320351862431770042961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F00AtanP1 * (q11EdgeS001G014082F00AtanDown ^ 2)) = q11EdgeS001G014082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00AtanDown ^ 2) 1 q11EdgeS001G014082F00AtanP1 q11EdgeS001G014082F00AtanP2 q11EdgeS001G014082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_02ce299c157be1c0 : q11EdgeS001G014082F00AtanP3 = N3.frac (2260309201764802511379318525320346279637283060337332431868014041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanP3_exact : (q11EdgeS001G014082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G014082F00AtanP3 = N3.frac (2260309201764802511379318525320346279637283060337332431868014041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02ce299c157be1c0
  have hBridge2 : q11EdgeS001G014082F00AtanP2 = N3.frac (1722312295631675518777320351862431770042961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08eb0ae01178bab8
  have hBridge3 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge10 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1722312295631675518777320351862431770042961 : Int) * (1312368963223252822281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2260309201764802511379318525320346279637283060337332431868014041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F00AtanP2 * (q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (2260309201764802511379318525320346279637283060337332431868014041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2260309201764802511379318525320346279637283060337332431868014041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2260309201764802511379318525320346279637283060337332431868014041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F00AtanP2 * (q11EdgeS001G014082F00AtanDown ^ 2)) = q11EdgeS001G014082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00AtanDown ^ 2) 2 q11EdgeS001G014082F00AtanP2 q11EdgeS001G014082F00AtanP3 q11EdgeS001G014082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df8f64fba16c55f2 : q11EdgeS001G014082F00AtanP4 = N3.frac (2966359643684052050280378379355381568720723452593613278008076017178056762543785647521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanP4_exact : (q11EdgeS001G014082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G014082F00AtanP4 = N3.frac (2966359643684052050280378379355381568720723452593613278008076017178056762543785647521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df8f64fba16c55f2
  have hBridge2 : q11EdgeS001G014082F00AtanP3 = N3.frac (2260309201764802511379318525320346279637283060337332431868014041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02ce299c157be1c0
  have hBridge3 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge10 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2260309201764802511379318525320346279637283060337332431868014041 : Int) * (1312368963223252822281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2966359643684052050280378379355381568720723452593613278008076017178056762543785647521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F00AtanP3 * (q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (2966359643684052050280378379355381568720723452593613278008076017178056762543785647521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2966359643684052050280378379355381568720723452593613278008076017178056762543785647521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2966359643684052050280378379355381568720723452593613278008076017178056762543785647521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F00AtanP3 * (q11EdgeS001G014082F00AtanDown ^ 2)) = q11EdgeS001G014082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00AtanDown ^ 2) 3 q11EdgeS001G014082F00AtanP3 q11EdgeS001G014082F00AtanP4 q11EdgeS001G014082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a4a2e21d305f77e : q11EdgeS001G014082F00AtanP5 = N3.frac (3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanP5_exact : (q11EdgeS001G014082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G014082F00AtanP5 = N3.frac (3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a4a2e21d305f77e
  have hBridge2 : q11EdgeS001G014082F00AtanP4 = N3.frac (2966359643684052050280378379355381568720723452593613278008076017178056762543785647521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df8f64fba16c55f2
  have hBridge3 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge10 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2966359643684052050280378379355381568720723452593613278008076017178056762543785647521 : Int) * (1312368963223252822281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F00AtanP4 * (q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F00AtanP4 * (q11EdgeS001G014082F00AtanDown ^ 2)) = q11EdgeS001G014082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00AtanDown ^ 2) 4 q11EdgeS001G014082F00AtanP4 q11EdgeS001G014082F00AtanP5 q11EdgeS001G014082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a6e8024ff522a69 : q11EdgeS001G014082F00AtanP6 = N3.frac (5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanP6_exact : (q11EdgeS001G014082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G014082F00AtanP6 = N3.frac (5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a6e8024ff522a69
  have hBridge2 : q11EdgeS001G014082F00AtanP5 = N3.frac (3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a4a2e21d305f77e
  have hBridge3 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36226633341 : Int) * (36226633341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1312368963223252822281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F00AtanDown ^ 2) = (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanDown) := pow_two q11EdgeS001G014082F00AtanDown
  have hBridge10 : (q11EdgeS001G014082F00AtanDown ^ 2) = N3.frac (1312368963223252822281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3892958330128937051217410189457441708358990874792610579566120101959915380560516221872536285369964321215401 : Int) * (1312368963223252822281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F00AtanP5 * (q11EdgeS001G014082F00AtanDown ^ 2)) = N3.frac (5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F00AtanP5 * (q11EdgeS001G014082F00AtanDown ^ 2)) = q11EdgeS001G014082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F00AtanDown ^ 2) 5 q11EdgeS001G014082F00AtanP5 q11EdgeS001G014082F00AtanP6 q11EdgeS001G014082F00AtanP5_exact hBridge19
def q11EdgeS001G014082F00AtanSeries : QI := ⟨((565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Rat) / (5005 * 2 ^ 520)), ((565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G014082F00AtanShifted : QI := ⟨((565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Rat) / (5005 * 2 ^ 520)), ((565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G014082F00AtanPositive : QI := ⟨((503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423 : Rat) / (95462799072265625 * 2 ^ 520)), ((503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G014082F00AtanValue : QI := ⟨((1690895293107 : Rat) / 1099511627776), ((1690895293109 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6caec6321af7e579 : q11EdgeS001G014082F00AtanSeries.lo = N3.frac (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_707b665cd582a014 : q11EdgeS001G014082F00AtanSeries.hi = N3.frac (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanSeries_exact : atser q11EdgeS001G014082F00AtanRatio = q11EdgeS001G014082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082F00AtanRatio q11EdgeS001G014082F00AtanDown q11EdgeS001G014082F00AtanUp q11EdgeS001G014082F00AtanH0 q11EdgeS001G014082F00AtanP6 q11EdgeS001G014082F00AtanSeries
    q11EdgeS001G014082F00AtanDown_exact q11EdgeS001G014082F00AtanUp_exact q11EdgeS001G014082F00AtanH0_exact q11EdgeS001G014082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F00AtanDown = N3.frac (36226633341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082F00AtanUp = N3.frac (18113316671) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G014082F00AtanH0 = N3.frac (993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a13481edac13fe1
  have hBridge7 : q11EdgeS001G014082F00AtanP6 = N3.frac (5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a6e8024ff522a69
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36226633341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36226633341 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (36226633341 : Int) * (993806692800950534228644667961404844642169678074310243629721965451504023180772676480886856667864689724093802360200159678437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (36002270671931859299779180645612503246112949274306044147454318612185505764756216311944302351012755132035476631593491596040389662968017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanH0) = N3.frac (36002270671931859299779180645612503246112949274306044147454318612185505764756216311944302351012755132035476631593491596040389662968017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36226633341 : Int) * (5108997687582638708422084609194772979152058059607228008286593440594503836765513621085613773258179055932879254938775717373149681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (185081785968073121127280667804178317969475844410934971529584130218352755554321977344609736533763563588605947475092291316711337171898114221 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanP6) = N3.frac (185081785968073121127280667804178317969475844410934971529584130218352755554321977344609736533763563588605947475092291316711337171898114221) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (185081785968073121127280667804178317969475844410934971529584130218352755554321977344609736533763563588605947475092291316711337171898114221 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (185081785968073121127280667804178317969475844410934971529584130218352755554321977344609736533763563588605947475092291316711337171898114221 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanP6) / (13 : Rat)) = N3.frac (185081785968073121127280667804178317969475844410934971529584130218352755554321977344609736533763563588605947475092291316711337171898114221) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((36002270671931859299779180645612503246112949274306044147454318612185505764756216311944302351012755132035476631593491596040389662968017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (185081785968073121127280667804178317969475844410934971529584130218352755554321977344609736533763563588605947475092291316711337171898114221 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanH0) - ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanP6) / (13 : Rat))) = N3.frac (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((36002270671931859299779180645612503246112949274306044147454318612185505764756216311944302351012755132035476631593491596040389662968017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (185081785968073121127280667804178317969475844410934971529584130218352755554321977344609736533763563588605947475092291316711337171898114221 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (565812969540688340019866510929092161920193391543653309028665853967179393296292942319585160922882130562492987271105893333786610033037557726512519352113558823981 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanH0) + ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanP6) / (13 : Rat))) = N3.frac (565812969540688340019866510929092161920193391543653309028665853967179393296292942319585160922882130562492987271105893333786610033037557726512519352113558823981) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18113316671 : Int) * 1099511627776 - (36226633341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G014082F00AtanUp - q11EdgeS001G014082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((565812969540688340019866510929092161920193391543653309028665853967179393296292942319585160922882130562492987271105893333786610033037557726512519352113558823981 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanH0) + ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F00AtanUp - q11EdgeS001G014082F00AtanDown)) = N3.frac (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082F00AtanSeries.lo = N3.frac (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6caec6321af7e579
  have hBridge52 : q11EdgeS001G014082F00AtanSeries.hi = N3.frac (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_707b665cd582a014
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanH0) - ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanP6) / (13 : Rat))) = q11EdgeS001G014082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanH0) + ((q11EdgeS001G014082F00AtanDown * q11EdgeS001G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F00AtanUp - q11EdgeS001G014082F00AtanDown)) = q11EdgeS001G014082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c6b999a9c78d0c9 : q11EdgeS001G014082F00AtanShifted.lo = N3.frac (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1af59830d1682606 : q11EdgeS001G014082F00AtanShifted.hi = N3.frac (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanShifted_exact : atanS q11EdgeS001G014082F00AtanReduced = q11EdgeS001G014082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082F00AtanReduced q11EdgeS001G014082F00AtanRatio q11EdgeS001G014082F00AtanIndex q11EdgeS001G014082F00AtanSeries q11EdgeS001G014082F00AtanShifted
    q11EdgeS001G014082F00AtanIndex_exact q11EdgeS001G014082F00AtanRatio_exact q11EdgeS001G014082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F00AtanSeries.lo = N3.frac (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6caec6321af7e579
  have hBridge5 : q11EdgeS001G014082F00AtanSeries.hi = N3.frac (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_707b665cd582a014
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082F00AtanSeries.lo) = N3.frac (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082F00AtanSeries.hi) = N3.frac (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082F00AtanShifted.lo = N3.frac (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c6b999a9c78d0c9
  have hBridge17 : q11EdgeS001G014082F00AtanShifted.hi = N3.frac (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1af59830d1682606
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082F00AtanSeries.lo) = q11EdgeS001G014082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082F00AtanSeries.hi) = q11EdgeS001G014082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0e59ccfe228c8dff : q11EdgeS001G014082F00AtanPositive.lo = N3.frac (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fbe13a0cdbd0696 : q11EdgeS001G014082F00AtanPositive.hi = N3.frac (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F00AtanPositive_exact : atanP q11EdgeS001G014082F00AtanMagnitude = q11EdgeS001G014082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082F00AtanMagnitude q11EdgeS001G014082F00AtanReduced q11EdgeS001G014082F00AtanShifted q11EdgeS001G014082F00AtanPositive
    q11EdgeS001G014082F00AtanReduced_exact q11EdgeS001G014082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F00AtanMagnitude = N3.frac (12112549690838863487) (399083452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt7 : (1 : Int) * 399083452500000000 < (12112549690838863487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11713466238338863486 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082F00AtanShifted.lo = N3.frac (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c6b999a9c78d0c9
  have hBridge24 : q11EdgeS001G014082F00AtanShifted.hi = N3.frac (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1af59830d1682606
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (565812969556312691514198052047157056055308188903925042732704034577229473879217927872378087851584262608325764586760827124049250180629274844787357220071541154861 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F00AtanShifted.hi) = N3.frac (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (565812969540688339877353535733675858652187277334436004192169453770759465218513162051453539146054208007143490140107949370560030477216493412644789729752010873811 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F00AtanShifted.lo) = N3.frac (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082F00AtanPositive.lo = N3.frac (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e59ccfe228c8dff
  have hBridge46 : q11EdgeS001G014082F00AtanPositive.hi = N3.frac (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fbe13a0cdbd0696
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F00AtanShifted.hi) = q11EdgeS001G014082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F00AtanShifted.lo) = q11EdgeS001G014082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082F00AtanValue_exact : atanI q11EdgeS001G014082F00AtanArgument = q11EdgeS001G014082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082F00AtanArgument q11EdgeS001G014082F00AtanMagnitude q11EdgeS001G014082F00AtanPositive q11EdgeS001G014082F00AtanValue
    q11EdgeS001G014082F00AtanMagnitude_exact q11EdgeS001G014082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F00AtanArgument = N3.frac (12112549690838863487) (399083452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt7 : (0 : Int) * 399083452500000000 ≤ (12112549690838863487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12112549690838863487 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F00AtanPositive.lo = N3.frac (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e59ccfe228c8dff
  have hBridge10 : q11EdgeS001G014082F00AtanPositive.hi = N3.frac (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fbe13a0cdbd0696
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1690895293107 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 196675700767251874971000508813377390292910845335444077902575248428059557445942264040966598461844817521694900107961165761652665601442617879092762709239166968901416527748661248 rfl
  have hInt13 : (503905151360014017030515825591408341766430739769150443265794237133737345347406208992016714120418363001611507232866076615919668084617989737474454737942669267248025326051812423 : Int) * 1099511627776 < ((1690895293107 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130990699083151926217319779839065284843975023473466707524702217518363435574165658902848737779978188609108856973207597346369981778800509965545422902457370631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G014082F00AtanPositive.lo) = N3.frac (1690895293107) 1099511627776 := root129_rdn_cert (1690895293107 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1690895293109 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 196675705557330667876273252801772593031262874351551790717887118403322306208449700067012656165551794310358801094474976065806998688338576737660330372667334847319828135344603135 rfl
  have hInt17 : (503905151360312027889485328937581922917665022173439592953973604008422883021275399014561263257301015779347518775194516860072550466051451607063918093296329560574495367879826361 : Int) * 1099511627776 ≤ (1690895293109 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130990694293073133312047035850670082105622994457358994709390347543100686811658222876802680076271211820444955986693787042215648691904551106977855239029202752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G014082F00AtanPositive.hi) = N3.frac (1690895293109) 1099511627776 := root129_rup_cert (1690895293109 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082F00AtanValue.lo = N3.frac (1690895293107) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G014082F00AtanValue.hi = N3.frac (1690895293109) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690895293107 : Int) * 1099511627776 = (1690895293107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082F00AtanPositive.lo) = q11EdgeS001G014082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690895293109 : Int) * 1099511627776 = (1690895293109 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082F00AtanPositive.hi) = q11EdgeS001G014082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082F00 : EV := ⟨⟨((46500514193 : Rat) / 137438953472), ((93001028387 : Rat) / 274877906944)⟩, ⟨((585995927131 : Rat) / 549755813888), ((1171991854263 : Rat) / 1099511627776)⟩, ⟨((1690895293107 : Rat) / 1099511627776), ((1690895293109 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G014082F00AtU_exact : edge q11EdgeS001G014082F00U q11EdgeS001G014082Y = q11EdgeS001G014082F00 := by
  refine q11Edge082_exact q11EdgeS001G014082F00U q11EdgeS001G014082Y q11EdgeS001G014082F00LogArgument q11EdgeS001G014082F00AtanArgument q11EdgeS001G014082F00LogValue q11EdgeS001G014082F00AtanValue q11EdgeS001G014082F00
    q11EdgeS001G014082F00LogArgument_exact q11EdgeS001G014082F00AtanArgument_exact q11EdgeS001G014082F00LogValue_exact q11EdgeS001G014082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F00U = N3.frac (36337649072516590461) (12521866988326445000) := rfl
  have hBridge5 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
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
  have hInt17 : 0 < (12521866988326445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12521866988326444999 rfl
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (36337649072516590461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36337649072516590461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082F00LogValue.lo = N3.frac (585995927131) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G014082F00LogValue.hi = N3.frac (1171991854263) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (585995927131 : Int) * (549755813888 : Int) = (585995927131 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.lo) = N3.frac (585995927131) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1171991854263 : Int) * (1099511627776 : Int) = (1171991854263 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.hi) = N3.frac (1171991854263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082F00AtanValue.lo = N3.frac (1690895293107) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G014082F00AtanValue.hi = N3.frac (1690895293109) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((585995927131 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36240113243 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.lo) - (1 : Rat)) = N3.frac (36240113243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6883969177564684166008668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36337649072516590461 : Int) * (36240113243 : Int) * (6883969177564684166008668160000 : Int) = (1316880517372395157302893575023 : Int) * 12521866988326445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.lo) - (1 : Rat))) = N3.frac (1316880517372395157302893575023) (6883969177564684166008668160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (1690895293107 : Int) * (86049614719558552075108352 : Int) = (12652656213546393973453125 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082F00AtanValue.lo) = N3.frac (12652656213546393973453125) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6883969177564684166008668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6883969177564684166008668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1316880517372395157302893575023 : Int) * 86049614719558552075108352 + (12652656213546393973453125 : Int) * 6883969177564684166008668160000) * (6883969177564684166008668160000 : Int) = (2329093014456106675179143575023 : Int) * 6883969177564684166008668160000 * 86049614719558552075108352 := rfl
  have hBridge57 : ((q11EdgeS001G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F00AtanValue.lo)) = N3.frac (2329093014456106675179143575023) (6883969177564684166008668160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1171991854263 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72480226487 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.hi) - (1 : Rat)) = N3.frac (72480226487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36337649072516590461 : Int) * (72480226487 : Int) * (13767938355129368332017336320000 : Int) = (2633761034781127963678303740507 : Int) * 12521866988326445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.hi) - (1 : Rat))) = N3.frac (2633761034781127963678303740507) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (1690895293109 : Int) * (86049614719558552075108352 : Int) = (12652656213561359602921875 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082F00AtanValue.hi) = N3.frac (12652656213561359602921875) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2633761034781127963678303740507 : Int) * 86049614719558552075108352 + (12652656213561359602921875 : Int) * 13767938355129368332017336320000) * (13767938355129368332017336320000 : Int) = (4658186028950945500145803740507 : Int) * 13767938355129368332017336320000 * 86049614719558552075108352 := rfl
  have hBridge77 : ((q11EdgeS001G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F00AtanValue.hi)) = N3.frac (4658186028950945500145803740507) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6883969177564684166008668160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (372004113544 : Int) * 6883969177564684166008668160000 ≤ (2329093014456106675179143575023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2175483833331913098293147598848 rfl
  have hInt80 : (2329093014456106675179143575023 : Int) * 1099511627776 < ((372004113544 : Int)+1) * 6883969177564684166008668160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4708485344232771067715520561151 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F00AtanValue.lo))) = N3.frac (372004113544) 1099511627776 := root129_rdn_cert (372004113544 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13767938355129368332017336320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((372004113548 : Int)-1) * 13767938355129368332017336320000 < (4658186028950945500145803740507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5633601661411940102913950482431 rfl
  have hInt84 : (4658186028950945500145803740507 : Int) * 1099511627776 ≤ (372004113548 : Int) * 13767938355129368332017336320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8134336693717428229103385837568 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F00AtanValue.hi))) = N3.frac (372004113548) 1099511627776 := root129_rup_cert (372004113548 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082F00.g.lo = N3.frac (46500514193) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (372004113544 : Int) * 137438953472 = (46500514193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F00AtanValue.lo))) = q11EdgeS001G014082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082F00.g.hi = N3.frac (93001028387) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (372004113548 : Int) * 274877906944 = (93001028387 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F00AtanValue.hi))) = q11EdgeS001G014082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082F00.l.lo = N3.frac (585995927131) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (585995927131 : Int) * 549755813888 = (585995927131 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.lo) = q11EdgeS001G014082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082F00.l.hi = N3.frac (1171991854263) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1171991854263 : Int) * 1099511627776 = (1171991854263 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F00LogValue.hi) = q11EdgeS001G014082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082F00.a.lo = N3.frac (1690895293107) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690895293107 : Int) * 1099511627776 = (1690895293107 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G014082F00AtanValue.lo = q11EdgeS001G014082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082F00.a.hi = N3.frac (1690895293109) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690895293109 : Int) * 1099511627776 = (1690895293109 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G014082F00AtanValue.hi = q11EdgeS001G014082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082F00_exact : edge (q11EdgeS001G014082X + frequencyEdge 0) q11EdgeS001G014082Y = q11EdgeS001G014082F00 := by
  rw [q11EdgeS001G014082F00U_exact]
  exact q11EdgeS001G014082F00AtU_exact

end Li2Lean.P0.Q11Data
end
