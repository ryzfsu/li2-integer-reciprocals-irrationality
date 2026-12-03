/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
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
def q11EdgeS003G002082F02U : Rat := ((24636331179974190260909 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082F02LogArgument : Rat := ((608113004878597031647372629827871945493506281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082F02AtanArgument : Rat := ((24636331179974190260909 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082F02U_exact : q11EdgeS003G002082X + frequencyEdge 2 = q11EdgeS003G002082F02U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 2 + (5 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (24636331179974190260909 : Int) * 5044400025523104205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G002082X + frequencyEdge 2) = N3.frac (24636331179974190260909) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082F02U = N3.frac (24636331179974190260909) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24636331179974190260909 : Int) * 5044400025523104205000 = (24636331179974190260909 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X + frequencyEdge 2) = q11EdgeS003G002082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082F02LogArgument_exact : q11EdgeS003G002082F02U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082F02LogArgument := by
  have hBridge1 : q11EdgeS003G002082F02U = N3.frac (24636331179974190260909) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24636331179974190260909 : Int) * (24636331179974190260909 : Int) * (25445971617497494354832848259288682025000000 : Int) = (606948814009368477840170129827871945493506281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082F02U * q11EdgeS003G002082F02U) = N3.frac (606948814009368477840170129827871945493506281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02U ^ 2) = (q11EdgeS003G002082F02U * q11EdgeS003G002082F02U) := pow_two q11EdgeS003G002082F02U
  have hBridge8 : (q11EdgeS003G002082F02U ^ 2) = N3.frac (606948814009368477840170129827871945493506281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((606948814009368477840170129827871945493506281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (608113004878597031647372629827871945493506281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082F02U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (608113004878597031647372629827871945493506281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082F02LogArgument = N3.frac (608113004878597031647372629827871945493506281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (608113004878597031647372629827871945493506281 : Int) * 25445971617497494354832848259288682025000000 = (608113004878597031647372629827871945493506281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082F02U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082F02AtanArgument_exact : q11EdgeS003G002082F02U / q11EdgeS003G002082Y = q11EdgeS003G002082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G002082F02U = N3.frac (24636331179974190260909) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24636331179974190260909 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (24636331179974190260909 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082F02U / q11EdgeS003G002082Y) = N3.frac (24636331179974190260909) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082F02AtanArgument = N3.frac (24636331179974190260909) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24636331179974190260909 : Int) * 1078976769550000000000 = (24636331179974190260909 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082F02U / q11EdgeS003G002082Y) = q11EdgeS003G002082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082F02LogK : Int := 5
def q11EdgeS003G002082F02LogDown : Rat := ((410568007775 : Rat) / 549755813888)
def q11EdgeS003G002082F02LogUp : Rat := ((821136015551 : Rat) / 1099511627776)
def q11EdgeS003G002082F02LogY : Rat := ((-139187806113 : Rat) / 960323821663)
theorem q11EdgeS003G002082F02LogK_exact : logRed q11EdgeS003G002082F02LogArgument = q11EdgeS003G002082F02LogK := by
  have hBridge1 : q11EdgeS003G002082F02LogArgument = N3.frac (608113004878597031647372629827871945493506281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10932941860673162011852736195652450874540121 : Int) * 608113004878597031647372629827871945493506281 + (-261277668111727820852332716783606063699186468 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082F02LogArgument.num = (608113004878597031647372629827871945493506281 : Int) ∧ q11EdgeS003G002082F02LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (10932941860673162011852736195652450874540121) (-261277668111727820852332716783606063699186468) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 608113004878597031647372629827871945493506281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (608113004878597031647372629827871945493506281 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 608113004878597031647372629827871945493506281 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407135545879959909677325572148618912400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (608113004878597031647372629827871945493506281 : Int) * 1 * (407135545879959909677325572148618912400000000 : Int) = (608113004878597031647372629827871945493506281 : Int) * 25445971617497494354832848259288682025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082F02LogArgument / pow2z (4 : Int)) = N3.frac (608113004878597031647372629827871945493506281) (407135545879959909677325572148618912400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (407135545879959909677325572148618912400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407135545879959909677325572148618912399999999 rfl
  have hInt41 : (4 : Int) * 407135545879959909677325572148618912400000000 < (608113004878597031647372629827871945493506281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195796831115951456232815600889140186880518842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G002082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G002082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 608113004878597031647372629827871945493506281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G002082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G002082F02LogDown_exact : rdn (q11EdgeS003G002082F02LogArgument / pow2z q11EdgeS003G002082F02LogK) = q11EdgeS003G002082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogArgument = N3.frac (608113004878597031647372629827871945493506281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (814271091759919819354651144297237824800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608113004878597031647372629827871945493506281 : Int) * 1 * (814271091759919819354651144297237824800000000 : Int) = (608113004878597031647372629827871945493506281 : Int) * 25445971617497494354832848259288682025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F02LogArgument / pow2z q11EdgeS003G002082F02LogK) = N3.frac (608113004878597031647372629827871945493506281) (814271091759919819354651144297237824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (814271091759919819354651144297237824800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821136015550 : Int) * 814271091759919819354651144297237824800000000 ≤ (608113004878597031647372629827871945493506281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 531853877410454067191401156628063019990061056 rfl
  have hInt18 : (608113004878597031647372629827871945493506281 : Int) * 1099511627776 < ((821136015550 : Int)+1) * 814271091759919819354651144297237824800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282417214349465752163249987669174804809938943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082F02LogArgument / pow2z q11EdgeS003G002082F02LogK)) = N3.frac (821136015550) 1099511627776 := root129_rdn_cert (821136015550 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F02LogDown = N3.frac (410568007775) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821136015550 : Int) * 549755813888 = (410568007775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082F02LogArgument / pow2z q11EdgeS003G002082F02LogK)) = q11EdgeS003G002082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F02LogUp_exact : rup (q11EdgeS003G002082F02LogArgument / pow2z q11EdgeS003G002082F02LogK) = q11EdgeS003G002082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogArgument = N3.frac (608113004878597031647372629827871945493506281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (814271091759919819354651144297237824800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608113004878597031647372629827871945493506281 : Int) * 1 * (814271091759919819354651144297237824800000000 : Int) = (608113004878597031647372629827871945493506281 : Int) * 25445971617497494354832848259288682025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F02LogArgument / pow2z q11EdgeS003G002082F02LogK) = N3.frac (608113004878597031647372629827871945493506281) (814271091759919819354651144297237824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (814271091759919819354651144297237824800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821136015551 : Int)-1) * 814271091759919819354651144297237824800000000 < (608113004878597031647372629827871945493506281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531853877410454067191401156628063019990061055 rfl
  have hInt18 : (608113004878597031647372629827871945493506281 : Int) * 1099511627776 ≤ (821136015551 : Int) * 814271091759919819354651144297237824800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282417214349465752163249987669174804809938944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082F02LogArgument / pow2z q11EdgeS003G002082F02LogK)) = N3.frac (821136015551) 1099511627776 := root129_rup_cert (821136015551 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F02LogUp = N3.frac (821136015551) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821136015551 : Int) * 1099511627776 = (821136015551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082F02LogArgument / pow2z q11EdgeS003G002082F02LogK)) = q11EdgeS003G002082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F02LogY_exact : logCoordinate q11EdgeS003G002082F02LogDown = q11EdgeS003G002082F02LogY := by
  have hBridge1 : q11EdgeS003G002082F02LogDown = N3.frac (410568007775) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((410568007775 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-139187806113 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082F02LogDown - (1 : Rat)) = N3.frac (-139187806113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((410568007775 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (960323821663 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082F02LogDown + (1 : Rat)) = N3.frac (960323821663) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-139187806113 : Int) * 549755813888 * (960323821663 : Int) = (-139187806113 : Int) * 549755813888 * (960323821663 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082F02LogDown - (1 : Rat)) / (q11EdgeS003G002082F02LogDown + (1 : Rat))) = N3.frac (-139187806113) (960323821663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082F02LogDown = ((q11EdgeS003G002082F02LogDown - (1 : Rat)) / (q11EdgeS003G002082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082F02LogDown = N3.frac (-139187806113) (960323821663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt23 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-139187806113 : Int) * 960323821663 = (-139187806113 : Int) * 960323821663 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082F02LogDown = q11EdgeS003G002082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082F02LogH0 : Rat := ((258646669490530522777723571691645192354660284970503436381641686493811109714755436699634325960803428189695497929399022949388 : Rat) / 256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865)
def q11EdgeS003G002082F02LogH1 : Rat := ((282048998680771932221230597542647696263800607883535853746204979093206000702280745000220561536695201 : Rat) / 835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755)
def q11EdgeS003G002082F02LogH2 : Rat := ((61315722906730632824871201071236151602487065104046065170040026304640289888 : Rat) / 301972185244572210810623720884121491308249802690820875913014076122775878465)
def q11EdgeS003G002082F02LogH3 : Rat := ((9510908886919567786573080558562295865951484239031 : Rat) / 65487970755761246691287381388465568588141726139597)
def q11EdgeS003G002082F02LogH4 : Rat := ((10318799475322674430460180 : Rat) / 91299962402889513380471331)
def q11EdgeS003G002082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F02LogP1 : Rat := ((19373245370550080168769 : Rat) / 922221842453429428085569)
def q11EdgeS003G002082F02LogP2 : Rat := ((375322636187540113065768283891132931522975361 : Rat) / 850493126698198008977758199850202189456386053761)
def q11EdgeS003G002082F02LogP3 : Rat := ((7271217523982913486197539963516911809281491368112100576779908700609 : Rat) / 784343338297590157949672002296419457943505981015119158215620976942275009)
def q11EdgeS003G002082F02LogP4 : Rat := ((140867081234764595218335681359153849561064980624807970052474816733282219850929410213080321 : Rat) / 723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121)
def q11EdgeS003G002082F02LogP5 : Rat := ((2729052529394305265173161619444710685131916625028287374071676483554339935605106515362295254242880625227032694849 : Rat) / 667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849)
def q11EdgeS003G002082F02LogP6 : Rat := ((52870604281076211058831261365782901293354891400797036804887561691285376935644067711859473990942572792775447891963618482853618796970881 : Rat) / 615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081)
theorem q11EdgeS003G002082F02LogH6_exact : hsum (q11EdgeS003G002082F02LogY ^ 2) 6 0 = q11EdgeS003G002082F02LogH6 := by
  have hBridge1 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt2 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge6 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge8 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082F02LogH5_exact : hsum (q11EdgeS003G002082F02LogY ^ 2) 5 1 = q11EdgeS003G002082F02LogH5 := by
  have hBridge1 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt2 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge6 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge8 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19373245370550080168769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 922221842453429428085569 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH6)) = q11EdgeS003G002082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 5 0 q11EdgeS003G002082F02LogH6 q11EdgeS003G002082F02LogH5 q11EdgeS003G002082F02LogH6_exact hBridge32
theorem q11EdgeS003G002082F02LogH4_exact : hsum (q11EdgeS003G002082F02LogY ^ 2) 4 2 = q11EdgeS003G002082F02LogH4 := by
  have hBridge1 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt2 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge6 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge8 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogH4 = N3.frac (10318799475322674430460180) (91299962402889513380471331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10144440266987723708941259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19373245370550080168769 : Int) * (1 : Int) * (10144440266987723708941259 : Int) = (19373245370550080168769 : Int) * 922221842453429428085569 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH5) = N3.frac (19373245370550080168769) (10144440266987723708941259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10144440266987723708941259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91299962402889513380471331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10144440266987723708941259 + (19373245370550080168769 : Int) * 9) * (91299962402889513380471331 : Int) = (10318799475322674430460180 : Int) * 9 * 10144440266987723708941259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH5)) = N3.frac (10318799475322674430460180) (91299962402889513380471331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91299962402889513380471331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91299962402889513380471331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10318799475322674430460180 : Int) * 91299962402889513380471331 = (10318799475322674430460180 : Int) * 91299962402889513380471331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH5)) = q11EdgeS003G002082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 4 1 q11EdgeS003G002082F02LogH5 q11EdgeS003G002082F02LogH4 q11EdgeS003G002082F02LogH5_exact hBridge32
theorem q11EdgeS003G002082F02LogH3_exact : hsum (q11EdgeS003G002082F02LogY ^ 2) 3 3 = q11EdgeS003G002082F02LogH3 := by
  have hBridge1 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt2 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge6 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge8 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogH3 = N3.frac (9510908886919567786573080558562295865951484239031) (65487970755761246691287381388465568588141726139597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F02LogH4 = N3.frac (10318799475322674430460180) (91299962402889513380471331) := rfl
  have hInt19 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91299962402889513380471331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9355424393680178098755340198352224084020246591371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19373245370550080168769 : Int) * (10318799475322674430460180 : Int) * (9355424393680178098755340198352224084020246591371 : Int) = (22212070462769955402534337172867397418748235380 : Int) * 922221842453429428085569 * 91299962402889513380471331 := rfl
  have hBridge23 : ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH4) = N3.frac (22212070462769955402534337172867397418748235380) (9355424393680178098755340198352224084020246591371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9355424393680178098755340198352224084020246591371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65487970755761246691287381388465568588141726139597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9355424393680178098755340198352224084020246591371 + (22212070462769955402534337172867397418748235380 : Int) * 7) * (65487970755761246691287381388465568588141726139597 : Int) = (9510908886919567786573080558562295865951484239031 : Int) * 7 * 9355424393680178098755340198352224084020246591371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH4)) = N3.frac (9510908886919567786573080558562295865951484239031) (65487970755761246691287381388465568588141726139597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65487970755761246691287381388465568588141726139597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65487970755761246691287381388465568588141726139597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9510908886919567786573080558562295865951484239031 : Int) * 65487970755761246691287381388465568588141726139597 = (9510908886919567786573080558562295865951484239031 : Int) * 65487970755761246691287381388465568588141726139597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH4)) = q11EdgeS003G002082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 3 2 q11EdgeS003G002082F02LogH4 q11EdgeS003G002082F02LogH3 q11EdgeS003G002082F02LogH4_exact hBridge32
theorem q11EdgeS003G002082F02LogH2_exact : hsum (q11EdgeS003G002082F02LogY ^ 2) 2 4 = q11EdgeS003G002082F02LogH2 := by
  have hBridge1 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt2 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge6 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge8 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogH2 = N3.frac (61315722906730632824871201071236151602487065104046065170040026304640289888) (301972185244572210810623720884121491308249802690820875913014076122775878465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F02LogH3 = N3.frac (9510908886919567786573080558562295865951484239031) (65487970755761246691287381388465568588141726139597) := rfl
  have hInt19 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65487970755761246691287381388465568588141726139597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60394437048914442162124744176824298261649960538164175182602815224555175693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19373245370550080168769 : Int) * (9510908886919567786573080558562295865951484239031 : Int) * (60394437048914442162124744176824298261649960538164175182602815224555175693 : Int) = (184257171563238132549291378882370668167420913176377997487442216017022839 : Int) * 922221842453429428085569 * 65487970755761246691287381388465568588141726139597 := rfl
  have hBridge23 : ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH3) = N3.frac (184257171563238132549291378882370668167420913176377997487442216017022839) (60394437048914442162124744176824298261649960538164175182602815224555175693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60394437048914442162124744176824298261649960538164175182602815224555175693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301972185244572210810623720884121491308249802690820875913014076122775878465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60394437048914442162124744176824298261649960538164175182602815224555175693 + (184257171563238132549291378882370668167420913176377997487442216017022839 : Int) * 5) * (301972185244572210810623720884121491308249802690820875913014076122775878465 : Int) = (61315722906730632824871201071236151602487065104046065170040026304640289888 : Int) * 5 * 60394437048914442162124744176824298261649960538164175182602815224555175693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH3)) = N3.frac (61315722906730632824871201071236151602487065104046065170040026304640289888) (301972185244572210810623720884121491308249802690820875913014076122775878465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301972185244572210810623720884121491308249802690820875913014076122775878465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301972185244572210810623720884121491308249802690820875913014076122775878465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61315722906730632824871201071236151602487065104046065170040026304640289888 : Int) * 301972185244572210810623720884121491308249802690820875913014076122775878465 = (61315722906730632824871201071236151602487065104046065170040026304640289888 : Int) * 301972185244572210810623720884121491308249802690820875913014076122775878465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH3)) = q11EdgeS003G002082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 2 3 q11EdgeS003G002082F02LogH3 q11EdgeS003G002082F02LogH2 q11EdgeS003G002082F02LogH3_exact hBridge32
theorem q11EdgeS003G002082F02LogH1_exact : hsum (q11EdgeS003G002082F02LogY ^ 2) 1 5 = q11EdgeS003G002082F02LogH1 := by
  have hBridge1 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt2 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge6 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge8 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogH1 = N3.frac (282048998680771932221230597542647696263800607883535853746204979093206000702280745000220561536695201) (835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F02LogH2 = N3.frac (61315722906730632824871201071236151602487065104046065170040026304640289888) (301972185244572210810623720884121491308249802690820875913014076122775878465) := rfl
  have hInt19 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301972185244572210810623720884121491308249802690820875913014076122775878465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278485345045937680008981596614397719856654246092405456281520671036022390614459858354332277164371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19373245370550080168769 : Int) * (61315722906730632824871201071236151602487065104046065170040026304640289888 : Int) * (278485345045937680008981596614397719856654246092405456281520671036022390614459858354332277164371585 : Int) = (1187884544944750737416333642749992135715453930376799154894769352394536695940295548629428124107872 : Int) * 922221842453429428085569 * 301972185244572210810623720884121491308249802690820875913014076122775878465 := rfl
  have hBridge23 : ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH2) = N3.frac (1187884544944750737416333642749992135715453930376799154894769352394536695940295548629428124107872) (278485345045937680008981596614397719856654246092405456281520671036022390614459858354332277164371585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278485345045937680008981596614397719856654246092405456281520671036022390614459858354332277164371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278485345045937680008981596614397719856654246092405456281520671036022390614459858354332277164371585 + (1187884544944750737416333642749992135715453930376799154894769352394536695940295548629428124107872 : Int) * 3) * (835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755 : Int) = (282048998680771932221230597542647696263800607883535853746204979093206000702280745000220561536695201 : Int) * 3 * 278485345045937680008981596614397719856654246092405456281520671036022390614459858354332277164371585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH2)) = N3.frac (282048998680771932221230597542647696263800607883535853746204979093206000702280745000220561536695201) (835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282048998680771932221230597542647696263800607883535853746204979093206000702280745000220561536695201 : Int) * 835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755 = (282048998680771932221230597542647696263800607883535853746204979093206000702280745000220561536695201 : Int) * 835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH2)) = q11EdgeS003G002082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 1 4 q11EdgeS003G002082F02LogH2 q11EdgeS003G002082F02LogH1 q11EdgeS003G002082F02LogH2_exact hBridge32
theorem q11EdgeS003G002082F02LogH0_exact : hsum (q11EdgeS003G002082F02LogY ^ 2) 0 6 = q11EdgeS003G002082F02LogH0 := by
  have hBridge1 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt2 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge6 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge8 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F02LogH0 = N3.frac (258646669490530522777723571691645192354660284970503436381641686493811109714755436699634325960803428189695497929399022949388) (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F02LogH1 = N3.frac (282048998680771932221230597542647696263800607883535853746204979093206000702280745000220561536695201) (835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755) := rfl
  have hInt19 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19373245370550080168769 : Int) * (282048998680771932221230597542647696263800607883535853746204979093206000702280745000220561536695201 : Int) * (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 : Int) = (1821401485986850168242118657458961871774989262239598988982534320204524962451512021654422589167506922435599538717530792523 : Int) * 922221842453429428085569 * 835456035137813040026944789843193159569962738277216368844562013108067171843379575062996831493114755 := rfl
  have hBridge23 : ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH1) = N3.frac (1821401485986850168242118657458961871774989262239598988982534320204524962451512021654422589167506922435599538717530792523) (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 + (1821401485986850168242118657458961871774989262239598988982534320204524962451512021654422589167506922435599538717530792523 : Int) * 1) * (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 : Int) = (258646669490530522777723571691645192354660284970503436381641686493811109714755436699634325960803428189695497929399022949388 : Int) * 1 * 256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH1)) = N3.frac (258646669490530522777723571691645192354660284970503436381641686493811109714755436699634325960803428189695497929399022949388) (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258646669490530522777723571691645192354660284970503436381641686493811109714755436699634325960803428189695497929399022949388 : Int) * 256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 = (258646669490530522777723571691645192354660284970503436381641686493811109714755436699634325960803428189695497929399022949388 : Int) * 256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F02LogY ^ 2) * q11EdgeS003G002082F02LogH1)) = q11EdgeS003G002082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 0 5 q11EdgeS003G002082F02LogH1 q11EdgeS003G002082F02LogH0 q11EdgeS003G002082F02LogH1_exact hBridge32
theorem q11EdgeS003G002082F02LogP0_exact : (q11EdgeS003G002082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F02LogP0 := by
  have hBridge1 : q11EdgeS003G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082F02LogP1_exact : (q11EdgeS003G002082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F02LogP1 := by
  have hBridge1 : q11EdgeS003G002082F02LogP1 = N3.frac (19373245370550080168769) (922221842453429428085569) := rfl
  have hBridge2 : q11EdgeS003G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt4 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge8 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge10 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19373245370550080168769 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 1 * 922221842453429428085569 := rfl
  have hBridge15 : (q11EdgeS003G002082F02LogP0 * (q11EdgeS003G002082F02LogY ^ 2)) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19373245370550080168769 : Int) * 922221842453429428085569 = (19373245370550080168769 : Int) * 922221842453429428085569 := rfl
  have hBridge19 : (q11EdgeS003G002082F02LogP0 * (q11EdgeS003G002082F02LogY ^ 2)) = q11EdgeS003G002082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 0 q11EdgeS003G002082F02LogP0 q11EdgeS003G002082F02LogP1 q11EdgeS003G002082F02LogP0_exact hBridge19
theorem q11EdgeS003G002082F02LogP2_exact : (q11EdgeS003G002082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F02LogP2 := by
  have hBridge1 : q11EdgeS003G002082F02LogP2 = N3.frac (375322636187540113065768283891132931522975361) (850493126698198008977758199850202189456386053761) := rfl
  have hBridge2 : q11EdgeS003G002082F02LogP1 = N3.frac (19373245370550080168769) (922221842453429428085569) := rfl
  have hBridge3 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt4 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge8 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge10 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge9.trans hBridge8
  have hInt11 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (850493126698198008977758199850202189456386053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19373245370550080168769 : Int) * (19373245370550080168769 : Int) * (850493126698198008977758199850202189456386053761 : Int) = (375322636187540113065768283891132931522975361 : Int) * 922221842453429428085569 * 922221842453429428085569 := rfl
  have hBridge15 : (q11EdgeS003G002082F02LogP1 * (q11EdgeS003G002082F02LogY ^ 2)) = N3.frac (375322636187540113065768283891132931522975361) (850493126698198008977758199850202189456386053761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (850493126698198008977758199850202189456386053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (850493126698198008977758199850202189456386053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375322636187540113065768283891132931522975361 : Int) * 850493126698198008977758199850202189456386053761 = (375322636187540113065768283891132931522975361 : Int) * 850493126698198008977758199850202189456386053761 := rfl
  have hBridge19 : (q11EdgeS003G002082F02LogP1 * (q11EdgeS003G002082F02LogY ^ 2)) = q11EdgeS003G002082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 1 q11EdgeS003G002082F02LogP1 q11EdgeS003G002082F02LogP2 q11EdgeS003G002082F02LogP1_exact hBridge19
theorem q11EdgeS003G002082F02LogP3_exact : (q11EdgeS003G002082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F02LogP3 := by
  have hBridge1 : q11EdgeS003G002082F02LogP3 = N3.frac (7271217523982913486197539963516911809281491368112100576779908700609) (784343338297590157949672002296419457943505981015119158215620976942275009) := rfl
  have hBridge2 : q11EdgeS003G002082F02LogP2 = N3.frac (375322636187540113065768283891132931522975361) (850493126698198008977758199850202189456386053761) := rfl
  have hBridge3 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt4 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge8 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge10 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge9.trans hBridge8
  have hInt11 : (850493126698198008977758199850202189456386053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (784343338297590157949672002296419457943505981015119158215620976942275009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375322636187540113065768283891132931522975361 : Int) * (19373245370550080168769 : Int) * (784343338297590157949672002296419457943505981015119158215620976942275009 : Int) = (7271217523982913486197539963516911809281491368112100576779908700609 : Int) * 850493126698198008977758199850202189456386053761 * 922221842453429428085569 := rfl
  have hBridge15 : (q11EdgeS003G002082F02LogP2 * (q11EdgeS003G002082F02LogY ^ 2)) = N3.frac (7271217523982913486197539963516911809281491368112100576779908700609) (784343338297590157949672002296419457943505981015119158215620976942275009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (784343338297590157949672002296419457943505981015119158215620976942275009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (784343338297590157949672002296419457943505981015119158215620976942275009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7271217523982913486197539963516911809281491368112100576779908700609 : Int) * 784343338297590157949672002296419457943505981015119158215620976942275009 = (7271217523982913486197539963516911809281491368112100576779908700609 : Int) * 784343338297590157949672002296419457943505981015119158215620976942275009 := rfl
  have hBridge19 : (q11EdgeS003G002082F02LogP2 * (q11EdgeS003G002082F02LogY ^ 2)) = q11EdgeS003G002082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 2 q11EdgeS003G002082F02LogP2 q11EdgeS003G002082F02LogP3 q11EdgeS003G002082F02LogP2_exact hBridge19
theorem q11EdgeS003G002082F02LogP4_exact : (q11EdgeS003G002082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F02LogP4 := by
  have hBridge1 : q11EdgeS003G002082F02LogP4 = N3.frac (140867081234764595218335681359153849561064980624807970052474816733282219850929410213080321) (723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121) := rfl
  have hBridge2 : q11EdgeS003G002082F02LogP3 = N3.frac (7271217523982913486197539963516911809281491368112100576779908700609) (784343338297590157949672002296419457943505981015119158215620976942275009) := rfl
  have hBridge3 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt4 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge8 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge10 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge9.trans hBridge8
  have hInt11 : (784343338297590157949672002296419457943505981015119158215620976942275009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7271217523982913486197539963516911809281491368112100576779908700609 : Int) * (19373245370550080168769 : Int) * (723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121 : Int) = (140867081234764595218335681359153849561064980624807970052474816733282219850929410213080321 : Int) * 784343338297590157949672002296419457943505981015119158215620976942275009 * 922221842453429428085569 := rfl
  have hBridge15 : (q11EdgeS003G002082F02LogP3 * (q11EdgeS003G002082F02LogY ^ 2)) = N3.frac (140867081234764595218335681359153849561064980624807970052474816733282219850929410213080321) (723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140867081234764595218335681359153849561064980624807970052474816733282219850929410213080321 : Int) * 723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121 = (140867081234764595218335681359153849561064980624807970052474816733282219850929410213080321 : Int) * 723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121 := rfl
  have hBridge19 : (q11EdgeS003G002082F02LogP3 * (q11EdgeS003G002082F02LogY ^ 2)) = q11EdgeS003G002082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 3 q11EdgeS003G002082F02LogP3 q11EdgeS003G002082F02LogP4 q11EdgeS003G002082F02LogP3_exact hBridge19
theorem q11EdgeS003G002082F02LogP5_exact : (q11EdgeS003G002082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F02LogP5 := by
  have hBridge1 : q11EdgeS003G002082F02LogP5 = N3.frac (2729052529394305265173161619444710685131916625028287374071676483554339935605106515362295254242880625227032694849) (667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849) := rfl
  have hBridge2 : q11EdgeS003G002082F02LogP4 = N3.frac (140867081234764595218335681359153849561064980624807970052474816733282219850929410213080321) (723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121) := rfl
  have hBridge3 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt4 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge8 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge10 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge9.trans hBridge8
  have hInt11 : (723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140867081234764595218335681359153849561064980624807970052474816733282219850929410213080321 : Int) * (19373245370550080168769 : Int) * (667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849 : Int) = (2729052529394305265173161619444710685131916625028287374071676483554339935605106515362295254242880625227032694849 : Int) * 723338558560877090932419731465968103523777262577676509822131613080577637959635995725538382245121 * 922221842453429428085569 := rfl
  have hBridge15 : (q11EdgeS003G002082F02LogP4 * (q11EdgeS003G002082F02LogY ^ 2)) = N3.frac (2729052529394305265173161619444710685131916625028287374071676483554339935605106515362295254242880625227032694849) (667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2729052529394305265173161619444710685131916625028287374071676483554339935605106515362295254242880625227032694849 : Int) * 667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849 = (2729052529394305265173161619444710685131916625028287374071676483554339935605106515362295254242880625227032694849 : Int) * 667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849 := rfl
  have hBridge19 : (q11EdgeS003G002082F02LogP4 * (q11EdgeS003G002082F02LogY ^ 2)) = q11EdgeS003G002082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 4 q11EdgeS003G002082F02LogP4 q11EdgeS003G002082F02LogP5 q11EdgeS003G002082F02LogP4_exact hBridge19
theorem q11EdgeS003G002082F02LogP6_exact : (q11EdgeS003G002082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F02LogP6 := by
  have hBridge1 : q11EdgeS003G002082F02LogP6 = N3.frac (52870604281076211058831261365782901293354891400797036804887561691285376935644067711859473990942572792775447891963618482853618796970881) (615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081) := rfl
  have hBridge2 : q11EdgeS003G002082F02LogP5 = N3.frac (2729052529394305265173161619444710685131916625028287374071676483554339935605106515362295254242880625227032694849) (667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849) := rfl
  have hBridge3 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hInt4 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge8 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge10 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge9.trans hBridge8
  have hInt11 : (667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2729052529394305265173161619444710685131916625028287374071676483554339935605106515362295254242880625227032694849 : Int) * (19373245370550080168769 : Int) * (615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081 : Int) = (52870604281076211058831261365782901293354891400797036804887561691285376935644067711859473990942572792775447891963618482853618796970881 : Int) * 667078618193619928855795981906977222033468300540945032188725070580796324031958245916830917848404990304571164651120758849 * 922221842453429428085569 := rfl
  have hBridge15 : (q11EdgeS003G002082F02LogP5 * (q11EdgeS003G002082F02LogY ^ 2)) = N3.frac (52870604281076211058831261365782901293354891400797036804887561691285376935644067711859473990942572792775447891963618482853618796970881) (615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52870604281076211058831261365782901293354891400797036804887561691285376935644067711859473990942572792775447891963618482853618796970881 : Int) * 615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081 = (52870604281076211058831261365782901293354891400797036804887561691285376935644067711859473990942572792775447891963618482853618796970881 : Int) * 615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081 := rfl
  have hBridge19 : (q11EdgeS003G002082F02LogP5 * (q11EdgeS003G002082F02LogY ^ 2)) = q11EdgeS003G002082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02LogY ^ 2) 5 q11EdgeS003G002082F02LogP5 q11EdgeS003G002082F02LogP6 q11EdgeS003G002082F02LogP5_exact hBridge19
def q11EdgeS003G002082F02LogPositive : QI := ⟨((3489633614635 : Rat) / 1099511627776), ((1744816807347 : Rat) / 549755813888)⟩
theorem q11EdgeS003G002082F02LogPositive_exact : logPos q11EdgeS003G002082F02LogArgument q11EdgeS003G002082F02LogK = q11EdgeS003G002082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082F02LogArgument q11EdgeS003G002082F02LogK q11EdgeS003G002082F02LogDown q11EdgeS003G002082F02LogUp q11EdgeS003G002082F02LogY q11EdgeS003G002082F02LogH0 q11EdgeS003G002082F02LogP6 q11EdgeS003G002082F02LogPositive
    q11EdgeS003G002082F02LogDown_exact q11EdgeS003G002082F02LogUp_exact q11EdgeS003G002082F02LogY_exact q11EdgeS003G002082F02LogH0_exact q11EdgeS003G002082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F02LogDown = N3.frac (410568007775) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082F02LogUp = N3.frac (821136015551) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082F02LogY = N3.frac (-139187806113) (960323821663) := rfl
  have hBridge7 : q11EdgeS003G002082F02LogH0 = N3.frac (258646669490530522777723571691645192354660284970503436381641686493811109714755436699634325960803428189695497929399022949388) (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865) := rfl
  have hBridge8 : q11EdgeS003G002082F02LogP6 = N3.frac (52870604281076211058831261365782901293354891400797036804887561691285376935644067711859473990942572792775447891963618482853618796970881) (615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (410568007775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410568007774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (960323821663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960323821662 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-139187806113 : Int) * 1 < (0 : Int) * 960323821663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139187806112 rfl
  have hBridge16 : q11EdgeS003G002082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082F02LogY) = N3.frac (139187806113) (960323821663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-139187806113) (960323821663))
  have hInt18 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-139187806113 : Int) * (258646669490530522777723571691645192354660284970503436381641686493811109714755436699634325960803428189695497929399022949388 : Int) * (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 : Int) = (-36000462484821154893894318692126566455449045676455760227088173332338911513422750458561347179831750000573055550306184168891054356008844 : Int) * 960323821663 * 256825268004543672609481453034186230482885295708263837392659152173606584752303924677979903371635921267259898390681492156865 := rfl
  have hBridge22 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0) = N3.frac (-36000462484821154893894318692126566455449045676455760227088173332338911513422750458561347179831750000573055550306184168891054356008844) (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36000462484821154893894318692126566455449045676455760227088173332338911513422750458561347179831750000573055550306184168891054356008844 : Int) * (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 : Int) = (-72000924969642309787788637384253132910898091352911520454176346664677823026845500917122694359663500001146111100612368337782108712017688 : Int) * 1 * 246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) = N3.frac (-72000924969642309787788637384253132910898091352911520454176346664677823026845500917122694359663500001146111100612368337782108712017688) (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (590785906735634534923358329081676041310082561535546904603224213277223894564265055373166845562133380435126934318666646446609205287754578604621801969664404703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139187806113 : Int) * (52870604281076211058831261365782901293354891400797036804887561691285376935644067711859473990942572792775447891963618482853618796970881 : Int) * (590785906735634534923358329081676041310082561535546904603224213277223894564265055373166845562133380435126934318666646446609205287754578604621801969664404703 : Int) = (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553 : Int) * 960323821663 * 615194472331807959772945850681145336608788759144942586288429971756365318037648520971350429677749340718248330760159289178585935089859760585950081 := rfl
  have hBridge32 : ((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) = N3.frac (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553) (590785906735634534923358329081676041310082561535546904603224213277223894564265055373166845562133380435126934318666646446609205287754578604621801969664404703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (960323821663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-139187806113 : Int) * (-139187806113 : Int) * (922221842453429428085569 : Int) = (19373245370550080168769 : Int) * 960323821663 * 960323821663 := rfl
  have hBridge37 : (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) = N3.frac (19373245370550080168769) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082F02LogY ^ 2) = (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogY) := pow_two q11EdgeS003G002082F02LogY
  have hBridge39 : (q11EdgeS003G002082F02LogY ^ 2) = N3.frac (19373245370550080168769) (922221842453429428085569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 922221842453429428085569 - (19373245370550080168769 : Int) * 1) * (922221842453429428085569 : Int) = (902848597082879347916800 : Int) * 1 * 922221842453429428085569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2)) = N3.frac (902848597082879347916800) (922221842453429428085569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (590785906735634534923358329081676041310082561535546904603224213277223894564265055373166845562133380435126934318666646446609205287754578604621801969664404703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (922221842453429428085569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (578375183191933239784817297723051327923484077840882842673300475099581468199731188049255303606370065707781171323367984382991479951957796500595665253538201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (902848597082879347916800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553 : Int) * 922221842453429428085569 * (578375183191933239784817297723051327923484077840882842673300475099581468199731188049255303606370065707781171323367984382991479951957796500595665253538201600 : Int) = (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553 : Int) * 590785906735634534923358329081676041310082561535546904603224213277223894564265055373166845562133380435126934318666646446609205287754578604621801969664404703 * (902848597082879347916800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))) = N3.frac (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553) (578375183191933239784817297723051327923484077840882842673300475099581468199731188049255303606370065707781171323367984382991479951957796500595665253538201600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (578375183191933239784817297723051327923484077840882842673300475099581468199731188049255303606370065707781171323367984382991479951957796500595665253538201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553 : Int) * (289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800 : Int) = (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553 : Int) * 1 * 578375183191933239784817297723051327923484077840882842673300475099581468199731188049255303606370065707781171323367984382991479951957796500595665253538201600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2)))) = N3.frac (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553) (289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G002082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G002082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G002082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((821136015551 : Int) * 549755813888 - (410568007775 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G002082F02LogUp - q11EdgeS003G002082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821136015550 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (410568007775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (821136015550 : Int) = (1 : Int) * 1099511627776 * (410568007775 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082F02LogUp - q11EdgeS003G002082F02LogDown) / q11EdgeS003G002082F02LogDown) = N3.frac (1) (821136015550) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72000924969642309787788637384253132910898091352911520454176346664677823026845500917122694359663500001146111100612368337782108712017688 : Int) * 289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800 - (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553 : Int) * 246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495) * (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) = (-6500593410317760312630345569913801086872031816920268847566455877115554647314276006194590701949483344911802548576161617088945034653274872561377067924534493421 : Int) * 246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 * 289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) = N3.frac (-6500593410317760312630345569913801086872031816920268847566455877115554647314276006194590701949483344911802548576161617088945034653274872561377067924534493421) (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6500593410317760312630345569913801086872031816920268847566455877115554647314276006194590701949483344911802548576161617088945034653274872561377067924534493421 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600) * (84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 : Int) = (269594149170811999090466034559470051832381930937788195701378337876483534703588130084792986527934782921141897720643802558635262744672813951091420913333258445292403104481819 : Int) * 22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) + ((q11EdgeS003G002082F02LogK : Rat) * L2.lo)) = N3.frac (269594149170811999090466034559470051832381930937788195701378337876483534703588130084792986527934782921141897720643802558635262744672813951091420913333258445292403104481819) (84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72000924969642309787788637384253132910898091352911520454176346664677823026845500917122694359663500001146111100612368337782108712017688 : Int) * 289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800 + (7358943417751583419833272043363818037670097559594308932463614947451955406670548575456940016553481139998217968333366700241332708073195296334795553 : Int) * 246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495) * (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) = (-6500593409184483026296601723259477192194003839119073823388932301516157945406674873567326221329114582362566453016436049965606562816109635518104992288975978259 : Int) * 246635422869747577728722724746507967844576553089427780655620038557311348711194009190831357428560866867624803622804313975083957481166495 * 289187591595966619892408648861525663961742038920441421336650237549790734099865594024627651803185032853890585661683992191495739975978898250297832626769100800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) = N3.frac (-6500593409184483026296601723259477192194003839119073823388932301516157945406674873567326221329114582362566453016436049965606562816109635518104992288975978259) (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821136015550 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6500593409184483026296601723259477192194003839119073823388932301516157945406674873567326221329114582362566453016436049965606562816109635518104992288975978259 : Int) * 821136015550 + (1 : Int) * 22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600) * (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) = (-6500593409157365174769927897618003091390464341849419400182852299435652358099003545198577932853319533320468390180164472550992371498843680798466857710903721747 : Int) * 22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 * 821136015550 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) + ((q11EdgeS003G002082F02LogUp - q11EdgeS003G002082F02LogDown) / q11EdgeS003G002082F02LogDown)) = N3.frac (-6500593409157365174769927897618003091390464341849419400182852299435652358099003545198577932853319533320468390180164472550992371498843680798466857710903721747) (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6500593409157365174769927897618003091390464341849419400182852299435652358099003545198577932853319533320468390180164472550992371498843680798466857710903721747 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600) * (84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 : Int) = (269594149175238555250331432566139077803375525316765158088497151439503372031277807523348445366300765225870656739885987701864558622641333271604711586033692739040742435388901 : Int) * 22267444552889429731715465962337476125054136996873989442922068291333886525689650739896329188845247529749575095949667398745171978150375165272933112261220761600 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) + ((q11EdgeS003G002082F02LogUp - q11EdgeS003G002082F02LogDown) / q11EdgeS003G002082F02LogDown)) + ((q11EdgeS003G002082F02LogK : Rat) * L2.hi)) = N3.frac (269594149175238555250331432566139077803375525316765158088497151439503372031277807523348445366300765225870656739885987701864558622641333271604711586033692739040742435388901) (84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3489633614635 : Int) * 84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 ≤ (269594149170811999090466034559470051832381930937788195701378337876483534703588130084792986527934782921141897720643802558635262744672813951091420913333258445292403104481819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75710898920614810794935959521197645583798205231847872793246941305279628629849355829201473538527397797939893739958051111023725208069119503839952666285181695560609687404544 rfl
  have hInt115 : (269594149170811999090466034559470051832381930937788195701378337876483534703588130084792986527934782921141897720643802558635262744672813951091420913333258445292403104481819 : Int) * 1099511627776 < ((3489633614635 : Int)+1) * 84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9232660927748797495604605825853883823909531725221483907352989615641264183602986165642311514135442205072096219566742127597688893151488884194612733881218304439390312595455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) + ((q11EdgeS003G002082F02LogK : Rat) * L2.lo))) = N3.frac (3489633614635) 1099511627776 := root129_rdn_cert (3489633614635 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3489633614694 : Int)-1) * 84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 < (269594149175238555250331432566139077803375525316765158088497151439503372031277807523348445366300765225870656739885987701864558622641333271604711586033692739040742435388901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16034396491008973314349618439794855634793209586758539548258646238671003308108289550609224381612569030660768886726859266475441519347528380927715398003499918009046113714175 rfl
  have hInt119 : (269594149175238555250331432566139077803375525316765158088497151439503372031277807523348445366300765225870656739885987701864558622641333271604711586033692739040742435388901 : Int) * 1099511627776 ≤ (3489633614694 : Int) * 84943559848363608290540565347051529407707736957069356700599930920920892813452341994843785052662840003011989959524793238621414101220608388034565400166400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68909163357354634976190946907256673772914527370310817152341284682249889505344052444234560671050270972351221072797933972145972581873080007106850002162900081990953886285824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) + ((q11EdgeS003G002082F02LogUp - q11EdgeS003G002082F02LogDown) / q11EdgeS003G002082F02LogDown)) + ((q11EdgeS003G002082F02LogK : Rat) * L2.hi))) = N3.frac (3489633614694) 1099511627776 := root129_rup_cert (3489633614694 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082F02LogPositive.lo = N3.frac (3489633614635) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G002082F02LogPositive.hi = N3.frac (1744816807347) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3489633614635 : Int) * 1099511627776 = (3489633614635 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) + ((q11EdgeS003G002082F02LogK : Rat) * L2.lo))) = q11EdgeS003G002082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3489633614694 : Int) * 549755813888 = (1744816807347 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082F02LogY * q11EdgeS003G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F02LogY) * q11EdgeS003G002082F02LogP6) / ((1 : Rat) - (q11EdgeS003G002082F02LogY ^ 2))))) + ((q11EdgeS003G002082F02LogUp - q11EdgeS003G002082F02LogDown) / q11EdgeS003G002082F02LogDown)) + ((q11EdgeS003G002082F02LogK : Rat) * L2.hi))) = q11EdgeS003G002082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082F02LogValue : QI := ⟨((3489633614635 : Rat) / 1099511627776), ((1744816807347 : Rat) / 549755813888)⟩
theorem q11EdgeS003G002082F02LogValue_exact : logI q11EdgeS003G002082F02LogArgument = q11EdgeS003G002082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082F02LogArgument q11EdgeS003G002082F02LogK q11EdgeS003G002082F02LogPositive q11EdgeS003G002082F02LogValue q11EdgeS003G002082F02LogK_exact q11EdgeS003G002082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F02LogArgument = N3.frac (608113004878597031647372629827871945493506281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (608113004878597031647372629827871945493506281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608113004878597031647372629827871945493506280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F02LogPositive.lo = N3.frac (3489633614635) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082F02LogPositive.hi = N3.frac (1744816807347) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G002082F02LogValue.lo = N3.frac (3489633614635) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082F02LogValue.hi = N3.frac (1744816807347) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3489633614635 : Int) * 1099511627776 = (3489633614635 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082F02LogPositive.lo = q11EdgeS003G002082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1744816807347 : Int) * 549755813888 = (1744816807347 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G002082F02LogPositive.hi = q11EdgeS003G002082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082F02AtanMagnitude : Rat := ((24636331179974190260909 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082F02AtanReduced : Rat := ((1078976769550000000000 : Rat) / 24636331179974190260909)
def q11EdgeS003G002082F02AtanRatio : Rat := ((1078976769550000000000 : Rat) / 24636331179974190260909)
def q11EdgeS003G002082F02AtanDown : Rat := ((48154390179 : Rat) / 1099511627776)
def q11EdgeS003G002082F02AtanUp : Rat := ((12038597545 : Rat) / 274877906944)
def q11EdgeS003G002082F02AtanIndex : Nat := 0
theorem q11EdgeS003G002082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082F02AtanArgument = q11EdgeS003G002082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082F02AtanArgument = N3.frac (24636331179974190260909) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (24636331179974190260909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24636331179974190260909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082F02AtanMagnitude = N3.frac (24636331179974190260909) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24636331179974190260909 : Int) * 1078976769550000000000 = (24636331179974190260909 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082F02AtanArgument = q11EdgeS003G002082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082F02AtanMagnitude = q11EdgeS003G002082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G002082F02AtanMagnitude = N3.frac (24636331179974190260909) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (24636331179974190260909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23557354410424190260908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (24636331179974190260909 : Int) = (1078976769550000000000 : Int) * 1 * (24636331179974190260909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082F02AtanMagnitude) = N3.frac (1078976769550000000000) (24636331179974190260909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082F02AtanReduced = N3.frac (1078976769550000000000) (24636331179974190260909) := rfl
  have hInt14 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 24636331179974190260909 = (1078976769550000000000 : Int) * 24636331179974190260909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082F02AtanMagnitude) = q11EdgeS003G002082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082F02AtanIndex_exact : atIdx q11EdgeS003G002082F02AtanReduced = q11EdgeS003G002082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G002082F02AtanReduced = N3.frac (1078976769550000000000) (24636331179974190260909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24636331179974190260909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24636331179974190260908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1078976769550000000000 : Int) * 8 < (1 : Int) * 24636331179974190260909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16004517023574190260908 rfl
  have hBridge13 : q11EdgeS003G002082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082F02AtanIndex]
theorem q11EdgeS003G002082F02AtanRatio_exact : (q11EdgeS003G002082F02AtanReduced - (q11EdgeS003G002082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082F02AtanReduced * ((q11EdgeS003G002082F02AtanIndex : Rat) / 4)) = q11EdgeS003G002082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G002082F02AtanReduced = N3.frac (1078976769550000000000) (24636331179974190260909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 1 - (0 : Int) * 24636331179974190260909) * (24636331179974190260909 : Int) = (1078976769550000000000 : Int) * 24636331179974190260909 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082F02AtanReduced - ((q11EdgeS003G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1078976769550000000000) (24636331179974190260909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24636331179974190260909 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082F02AtanReduced * ((q11EdgeS003G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082F02AtanReduced * ((q11EdgeS003G002082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1078976769550000000000 : Int) * 1 * (24636331179974190260909 : Int) = (1078976769550000000000 : Int) * 24636331179974190260909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F02AtanReduced - ((q11EdgeS003G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F02AtanReduced * ((q11EdgeS003G002082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1078976769550000000000) (24636331179974190260909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082F02AtanRatio = N3.frac (1078976769550000000000) (24636331179974190260909) := rfl
  have hInt35 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24636331179974190260909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1078976769550000000000 : Int) * 24636331179974190260909 = (1078976769550000000000 : Int) * 24636331179974190260909 := rfl
  have hBridge38 : ((q11EdgeS003G002082F02AtanReduced - ((q11EdgeS003G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F02AtanReduced * ((q11EdgeS003G002082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082F02AtanDown_exact : rdn q11EdgeS003G002082F02AtanRatio = q11EdgeS003G002082F02AtanDown := by
  have hBridge1 : q11EdgeS003G002082F02AtanRatio = N3.frac (1078976769550000000000) (24636331179974190260909) := rfl
  have hInt2 : 0 < (24636331179974190260909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48154390179 : Int) * 24636331179974190260909 ≤ (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 869902047406202787289 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 < ((48154390179 : Int)+1) * 24636331179974190260909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23766429132567987473619 rfl
  have hBridge5 : (rdn q11EdgeS003G002082F02AtanRatio) = N3.frac (48154390179) 1099511627776 := root129_rdn_cert (48154390179 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48154390179 : Int) * 1099511627776 = (48154390179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082F02AtanRatio) = q11EdgeS003G002082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082F02AtanUp_exact : rup q11EdgeS003G002082F02AtanRatio = q11EdgeS003G002082F02AtanUp := by
  have hBridge1 : q11EdgeS003G002082F02AtanRatio = N3.frac (1078976769550000000000) (24636331179974190260909) := rfl
  have hInt2 : 0 < (24636331179974190260909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48154390180 : Int)-1) * 24636331179974190260909 < (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869902047406202787288 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 ≤ (48154390180 : Int) * 24636331179974190260909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23766429132567987473620 rfl
  have hBridge5 : (rup q11EdgeS003G002082F02AtanRatio) = N3.frac (48154390180) 1099511627776 := root129_rup_cert (48154390180 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F02AtanUp = N3.frac (12038597545) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48154390180 : Int) * 274877906944 = (12038597545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082F02AtanRatio) = q11EdgeS003G002082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082F02AtanH0 : Rat := ((141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G002082F02AtanH1 : Rat := ((117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G002082F02AtanH2 : Rat := ((19408729547939552877072854350889289303558719867373750649414130594735566211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G002082F02AtanH3 : Rat := ((16052571758842135718521009674033176426689069865655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G002082F02AtanH4 : Rat := ((13277314408119318576899567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G002082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F02AtanP1 : Rat := ((2318845293511371652041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G002082F02AtanP2 : Rat := ((5377043495239839345879314352537141579465681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G002082F02AtanP3 : Rat := ((12468532001942836988525556598269831145483860211192810375033104921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G002082F02AtanP4 : Rat := ((28912596749701068214268367500571765134016339173350631266086654665898310496517456793761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G002082F02AtanP5 : Rat := ((67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G002082F02AtanP6 : Rat := ((155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G002082F02AtanH6_exact : hsum (-q11EdgeS003G002082F02AtanDown ^ 2) 6 0 = q11EdgeS003G002082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge8 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (-2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082F02AtanH5_exact : hsum (-q11EdgeS003G002082F02AtanDown ^ 2) 5 1 = q11EdgeS003G002082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge8 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (-2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2318845293511371652041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH6)) = q11EdgeS003G002082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F02AtanDown ^ 2) 5 0 q11EdgeS003G002082F02AtanH6 q11EdgeS003G002082F02AtanH5 q11EdgeS003G002082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc1eb60fa1029247 : q11EdgeS003G002082F02AtanH4 = N3.frac (13277314408119318576899567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanH4_exact : hsum (-q11EdgeS003G002082F02AtanDown ^ 2) 4 2 = q11EdgeS003G002082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge8 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (-2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F02AtanH4 = N3.frac (13277314408119318576899567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc1eb60fa1029247
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2318845293511371652041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2318845293511371652041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH5) = N3.frac (-2318845293511371652041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2318845293511371652041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277314408119318576899567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH5)) = N3.frac (13277314408119318576899567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277314408119318576899567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277314408119318576899567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH5)) = q11EdgeS003G002082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F02AtanDown ^ 2) 4 1 q11EdgeS003G002082F02AtanH5 q11EdgeS003G002082F02AtanH4 q11EdgeS003G002082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e3b33637771ecae : q11EdgeS003G002082F02AtanH3 = N3.frac (16052571758842135718521009674033176426689069865655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanH3_exact : hsum (-q11EdgeS003G002082F02AtanDown ^ 2) 3 3 = q11EdgeS003G002082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge8 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (-2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F02AtanH3 = N3.frac (16052571758842135718521009674033176426689069865655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e3b33637771ecae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F02AtanH4 = N3.frac (13277314408119318576899567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc1eb60fa1029247
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2318845293511371652041 : Int) * (13277314408119318576899567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3420893113970911674217640835133827075169729583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH4) = N3.frac (-3420893113970911674217640835133827075169729583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3420893113970911674217640835133827075169729583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16052571758842135718521009674033176426689069865655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH4)) = N3.frac (16052571758842135718521009674033176426689069865655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16052571758842135718521009674033176426689069865655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16052571758842135718521009674033176426689069865655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH4)) = q11EdgeS003G002082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F02AtanDown ^ 2) 3 2 q11EdgeS003G002082F02AtanH4 q11EdgeS003G002082F02AtanH3 q11EdgeS003G002082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5890ea2426be819e : q11EdgeS003G002082F02AtanH2 = N3.frac (19408729547939552877072854350889289303558719867373750649414130594735566211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanH2_exact : hsum (-q11EdgeS003G002082F02AtanDown ^ 2) 2 4 = q11EdgeS003G002082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge8 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (-2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F02AtanH2 = N3.frac (19408729547939552877072854350889289303558719867373750649414130594735566211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5890ea2426be819e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F02AtanH3 = N3.frac (16052571758842135718521009674033176426689069865655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e3b33637771ecae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2318845293511371652041 : Int) * (16052571758842135718521009674033176426689069865655 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-5317632924534949668683631456562874108720599651611577984707523896650265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH3) = N3.frac (-5317632924534949668683631456562874108720599651611577984707523896650265) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-5317632924534949668683631456562874108720599651611577984707523896650265 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19408729547939552877072854350889289303558719867373750649414130594735566211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH3)) = N3.frac (19408729547939552877072854350889289303558719867373750649414130594735566211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19408729547939552877072854350889289303558719867373750649414130594735566211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19408729547939552877072854350889289303558719867373750649414130594735566211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH3)) = q11EdgeS003G002082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F02AtanDown ^ 2) 2 3 q11EdgeS003G002082F02AtanH3 q11EdgeS003G002082F02AtanH2 q11EdgeS003G002082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d76544d951353f0 : q11EdgeS003G002082F02AtanH1 = N3.frac (117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanH1_exact : hsum (-q11EdgeS003G002082F02AtanDown ^ 2) 1 5 = q11EdgeS003G002082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge8 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (-2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F02AtanH1 = N3.frac (117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d76544d951353f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F02AtanH2 = N3.frac (19408729547939552877072854350889289303558719867373750649414130594735566211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5890ea2426be819e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2318845293511371652041 : Int) * (19408729547939552877072854350889289303558719867373750649414130594735566211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-45005841165274724130471816191989818987402016282218418884179693222879158859066843173858608786651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH2) = N3.frac (-45005841165274724130471816191989818987402016282218418884179693222879158859066843173858608786651) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-45005841165274724130471816191989818987402016282218418884179693222879158859066843173858608786651 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH2)) = N3.frac (117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH2)) = q11EdgeS003G002082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F02AtanDown ^ 2) 1 4 q11EdgeS003G002082F02AtanH2 q11EdgeS003G002082F02AtanH1 q11EdgeS003G002082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e4a83a9292b31655 : q11EdgeS003G002082F02AtanH0 = N3.frac (141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanH0_exact : hsum (-q11EdgeS003G002082F02AtanDown ^ 2) 0 6 = q11EdgeS003G002082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge8 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (-2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F02AtanH0 = N3.frac (141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4a83a9292b31655
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F02AtanH1 = N3.frac (117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d76544d951353f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2318845293511371652041 : Int) * (117344269452154230359334778390749396846186542680769247090434749350553447441358029721741338955151727 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-90701068979886019568691169422589085436944285330834699245445230206836339616207409667923041242346256097183432814601408269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH1) = N3.frac (-90701068979886019568691169422589085436944285330834699245445230206836339616207409667923041242346256097183432814601408269) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-90701068979886019568691169422589085436944285330834699245445230206836339616207409667923041242346256097183432814601408269 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH1)) = N3.frac (141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F02AtanDown ^ 2)) * q11EdgeS003G002082F02AtanH1)) = q11EdgeS003G002082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F02AtanDown ^ 2) 0 5 q11EdgeS003G002082F02AtanH1 q11EdgeS003G002082F02AtanH0 q11EdgeS003G002082F02AtanH1_exact hBridge33
theorem q11EdgeS003G002082F02AtanP0_exact : (q11EdgeS003G002082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_350e63b1262753ce : q11EdgeS003G002082F02AtanP1 = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanP1_exact : (q11EdgeS003G002082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G002082F02AtanP1 = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_350e63b1262753ce
  have hBridge2 : q11EdgeS003G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge10 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2318845293511371652041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F02AtanP0 * (q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2318845293511371652041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2318845293511371652041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F02AtanP0 * (q11EdgeS003G002082F02AtanDown ^ 2)) = q11EdgeS003G002082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02AtanDown ^ 2) 0 q11EdgeS003G002082F02AtanP0 q11EdgeS003G002082F02AtanP1 q11EdgeS003G002082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2653f792e1e22583 : q11EdgeS003G002082F02AtanP2 = N3.frac (5377043495239839345879314352537141579465681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanP2_exact : (q11EdgeS003G002082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G002082F02AtanP2 = N3.frac (5377043495239839345879314352537141579465681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2653f792e1e22583
  have hBridge2 : q11EdgeS003G002082F02AtanP1 = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_350e63b1262753ce
  have hBridge3 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge10 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2318845293511371652041 : Int) * (2318845293511371652041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5377043495239839345879314352537141579465681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F02AtanP1 * (q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (5377043495239839345879314352537141579465681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5377043495239839345879314352537141579465681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5377043495239839345879314352537141579465681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F02AtanP1 * (q11EdgeS003G002082F02AtanDown ^ 2)) = q11EdgeS003G002082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02AtanDown ^ 2) 1 q11EdgeS003G002082F02AtanP1 q11EdgeS003G002082F02AtanP2 q11EdgeS003G002082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_614e19b0dfe4aeeb : q11EdgeS003G002082F02AtanP3 = N3.frac (12468532001942836988525556598269831145483860211192810375033104921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanP3_exact : (q11EdgeS003G002082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G002082F02AtanP3 = N3.frac (12468532001942836988525556598269831145483860211192810375033104921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_614e19b0dfe4aeeb
  have hBridge2 : q11EdgeS003G002082F02AtanP2 = N3.frac (5377043495239839345879314352537141579465681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2653f792e1e22583
  have hBridge3 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge10 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5377043495239839345879314352537141579465681 : Int) * (2318845293511371652041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12468532001942836988525556598269831145483860211192810375033104921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F02AtanP2 * (q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (12468532001942836988525556598269831145483860211192810375033104921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12468532001942836988525556598269831145483860211192810375033104921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12468532001942836988525556598269831145483860211192810375033104921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F02AtanP2 * (q11EdgeS003G002082F02AtanDown ^ 2)) = q11EdgeS003G002082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02AtanDown ^ 2) 2 q11EdgeS003G002082F02AtanP2 q11EdgeS003G002082F02AtanP3 q11EdgeS003G002082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_97c8877ccf8f943a : q11EdgeS003G002082F02AtanP4 = N3.frac (28912596749701068214268367500571765134016339173350631266086654665898310496517456793761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanP4_exact : (q11EdgeS003G002082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G002082F02AtanP4 = N3.frac (28912596749701068214268367500571765134016339173350631266086654665898310496517456793761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97c8877ccf8f943a
  have hBridge2 : q11EdgeS003G002082F02AtanP3 = N3.frac (12468532001942836988525556598269831145483860211192810375033104921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_614e19b0dfe4aeeb
  have hBridge3 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge10 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12468532001942836988525556598269831145483860211192810375033104921 : Int) * (2318845293511371652041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (28912596749701068214268367500571765134016339173350631266086654665898310496517456793761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F02AtanP3 * (q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (28912596749701068214268367500571765134016339173350631266086654665898310496517456793761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28912596749701068214268367500571765134016339173350631266086654665898310496517456793761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (28912596749701068214268367500571765134016339173350631266086654665898310496517456793761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F02AtanP3 * (q11EdgeS003G002082F02AtanDown ^ 2)) = q11EdgeS003G002082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02AtanDown ^ 2) 3 q11EdgeS003G002082F02AtanP3 q11EdgeS003G002082F02AtanP4 q11EdgeS003G002082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_81aa8d9d3196eab1 : q11EdgeS003G002082F02AtanP5 = N3.frac (67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanP5_exact : (q11EdgeS003G002082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G002082F02AtanP5 = N3.frac (67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81aa8d9d3196eab1
  have hBridge2 : q11EdgeS003G002082F02AtanP4 = N3.frac (28912596749701068214268367500571765134016339173350631266086654665898310496517456793761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97c8877ccf8f943a
  have hBridge3 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge10 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28912596749701068214268367500571765134016339173350631266086654665898310496517456793761 : Int) * (2318845293511371652041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F02AtanP4 * (q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F02AtanP4 * (q11EdgeS003G002082F02AtanDown ^ 2)) = q11EdgeS003G002082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02AtanDown ^ 2) 4 q11EdgeS003G002082F02AtanP4 q11EdgeS003G002082F02AtanP5 q11EdgeS003G002082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a73cd3ea05010cc : q11EdgeS003G002082F02AtanP6 = N3.frac (155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanP6_exact : (q11EdgeS003G002082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G002082F02AtanP6 = N3.frac (155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3a73cd3ea05010cc
  have hBridge2 : q11EdgeS003G002082F02AtanP5 = N3.frac (67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81aa8d9d3196eab1
  have hBridge3 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48154390179 : Int) * (48154390179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2318845293511371652041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F02AtanDown ^ 2) = (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanDown) := pow_two q11EdgeS003G002082F02AtanDown
  have hBridge10 : (q11EdgeS003G002082F02AtanDown ^ 2) = N3.frac (2318845293511371652041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67043838896236503550418001643127861246610799825877001478506966294023744965065477522458469474794401591716201 : Int) * (2318845293511371652041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F02AtanP5 * (q11EdgeS003G002082F02AtanDown ^ 2)) = N3.frac (155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F02AtanP5 * (q11EdgeS003G002082F02AtanDown ^ 2)) = q11EdgeS003G002082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F02AtanDown ^ 2) 5 q11EdgeS003G002082F02AtanP5 q11EdgeS003G002082F02AtanP6 q11EdgeS003G002082F02AtanP5_exact hBridge19
def q11EdgeS003G002082F02AtanSeries : QI := ⟨((107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Rat) / (715 * 2 ^ 520)), ((107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G002082F02AtanShifted : QI := ⟨((107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Rat) / (715 * 2 ^ 520)), ((107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G002082F02AtanPositive : QI := ⟨((71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239 : Rat) / (13637542724609375 * 2 ^ 520)), ((71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS003G002082F02AtanValue : QI := ⟨((419746297247 : Rat) / 274877906944), ((839492594495 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_05dcba882112c122 : q11EdgeS003G002082F02AtanSeries.lo = N3.frac (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ebeaa85b43d30d8 : q11EdgeS003G002082F02AtanSeries.hi = N3.frac (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanSeries_exact : atser q11EdgeS003G002082F02AtanRatio = q11EdgeS003G002082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082F02AtanRatio q11EdgeS003G002082F02AtanDown q11EdgeS003G002082F02AtanUp q11EdgeS003G002082F02AtanH0 q11EdgeS003G002082F02AtanP6 q11EdgeS003G002082F02AtanSeries
    q11EdgeS003G002082F02AtanDown_exact q11EdgeS003G002082F02AtanUp_exact q11EdgeS003G002082F02AtanH0_exact q11EdgeS003G002082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F02AtanDown = N3.frac (48154390179) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082F02AtanUp = N3.frac (12038597545) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G002082F02AtanH0 = N3.frac (141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4a83a9292b31655
  have hBridge7 : q11EdgeS003G002082F02AtanP6 = N3.frac (155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3a73cd3ea05010cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (48154390179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48154390179 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (48154390179 : Int) * (141933042225800086411506863290743064002696874320276458506440819379528782871310058294962571389165234472877491025686510727411 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (6834699094633659981511617450238853422823834794282317994067454800974293695546036492022863132875004753908964095717479148904818404496569 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanH0) = N3.frac (6834699094633659981511617450238853422823834794282317994067454800974293695546036492022863132875004753908964095717479148904818404496569) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48154390179 : Int) * (155464290283472650328203686090660122285212712299474490894500996846338121950376557797817312802007319488840803231465806685794416241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7486288093211660518979552708195682696197986070079766931191183727643014431760517240171039875229152237079550875223768505244731176248648497139 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanP6) = N3.frac (7486288093211660518979552708195682696197986070079766931191183727643014431760517240171039875229152237079550875223768505244731176248648497139) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7486288093211660518979552708195682696197986070079766931191183727643014431760517240171039875229152237079550875223768505244731176248648497139 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7486288093211660518979552708195682696197986070079766931191183727643014431760517240171039875229152237079550875223768505244731176248648497139 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanP6) / (13 : Rat)) = N3.frac (7486288093211660518979552708195682696197986070079766931191183727643014431760517240171039875229152237079550875223768505244731176248648497139) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((6834699094633659981511617450238853422823834794282317994067454800974293695546036492022863132875004753908964095717479148904818404496569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7486288093211660518979552708195682696197986070079766931191183727643014431760517240171039875229152237079550875223768505244731176248648497139 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanH0) - ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanP6) / (13 : Rat))) = N3.frac (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((6834699094633659981511617450238853422823834794282317994067454800974293695546036492022863132875004753908964095717479148904818404496569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7486288093211660518979552708195682696197986070079766931191183727643014431760517240171039875229152237079550875223768505244731176248648497139 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (107414374662391698117956337472732079888709877083665435131340078114480120138352645039735921148647362206576735025952025380300446279279726530080888408606743774517 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanH0) + ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanP6) / (13 : Rat))) = N3.frac (107414374662391698117956337472732079888709877083665435131340078114480120138352645039735921148647362206576735025952025380300446279279726530080888408606743774517) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12038597545 : Int) * 1099511627776 - (48154390179 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G002082F02AtanUp - q11EdgeS003G002082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((107414374662391698117956337472732079888709877083665435131340078114480120138352645039735921148647362206576735025952025380300446279279726530080888408606743774517 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanH0) + ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F02AtanUp - q11EdgeS003G002082F02AtanDown)) = N3.frac (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082F02AtanSeries.lo = N3.frac (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05dcba882112c122
  have hBridge52 : q11EdgeS003G002082F02AtanSeries.hi = N3.frac (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ebeaa85b43d30d8
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanH0) - ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanP6) / (13 : Rat))) = q11EdgeS003G002082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanH0) + ((q11EdgeS003G002082F02AtanDown * q11EdgeS003G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F02AtanUp - q11EdgeS003G002082F02AtanDown)) = q11EdgeS003G002082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7eae0fca1741ca90 : q11EdgeS003G002082F02AtanShifted.lo = N3.frac (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f19c3982e9f3f5f : q11EdgeS003G002082F02AtanShifted.hi = N3.frac (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanShifted_exact : atanS q11EdgeS003G002082F02AtanReduced = q11EdgeS003G002082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082F02AtanReduced q11EdgeS003G002082F02AtanRatio q11EdgeS003G002082F02AtanIndex q11EdgeS003G002082F02AtanSeries q11EdgeS003G002082F02AtanShifted
    q11EdgeS003G002082F02AtanIndex_exact q11EdgeS003G002082F02AtanRatio_exact q11EdgeS003G002082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F02AtanSeries.lo = N3.frac (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05dcba882112c122
  have hBridge5 : q11EdgeS003G002082F02AtanSeries.hi = N3.frac (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ebeaa85b43d30d8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082F02AtanSeries.lo) = N3.frac (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082F02AtanSeries.hi) = N3.frac (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082F02AtanShifted.lo = N3.frac (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eae0fca1741ca90
  have hBridge17 : q11EdgeS003G002082F02AtanShifted.hi = N3.frac (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f19c3982e9f3f5f
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082F02AtanSeries.lo) = q11EdgeS003G002082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082F02AtanSeries.hi) = q11EdgeS003G002082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2b93dde442be485d : q11EdgeS003G002082F02AtanPositive.lo = N3.frac (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2d1383d39d89f9a : q11EdgeS003G002082F02AtanPositive.hi = N3.frac (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F02AtanPositive_exact : atanP q11EdgeS003G002082F02AtanMagnitude = q11EdgeS003G002082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082F02AtanMagnitude q11EdgeS003G002082F02AtanReduced q11EdgeS003G002082F02AtanShifted q11EdgeS003G002082F02AtanPositive
    q11EdgeS003G002082F02AtanReduced_exact q11EdgeS003G002082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F02AtanMagnitude = N3.frac (24636331179974190260909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (24636331179974190260909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23557354410424190260908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082F02AtanShifted.lo = N3.frac (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eae0fca1741ca90
  have hBridge24 : q11EdgeS003G002082F02AtanShifted.hi = N3.frac (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f19c3982e9f3f5f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (107414374664623748331432271918169921908011990992275682803345532487344417364484785832992053567033381070267131785331301636052252014649971832691579532600741250357 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F02AtanShifted.hi) = N3.frac (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (107414374662391697294464647219449422800959079182140338549561610405705757707322434999004333654990465787762348750745279301549850004665190953160459021255409089227 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F02AtanShifted.lo) = N3.frac (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082F02AtanPositive.lo = N3.frac (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b93dde442be485d
  have hBridge46 : q11EdgeS003G002082F02AtanPositive.hi = N3.frac (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d1383d39d89f9a
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F02AtanShifted.hi) = q11EdgeS003G002082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F02AtanShifted.lo) = q11EdgeS003G002082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082F02AtanValue_exact : atanI q11EdgeS003G002082F02AtanArgument = q11EdgeS003G002082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082F02AtanArgument q11EdgeS003G002082F02AtanMagnitude q11EdgeS003G002082F02AtanPositive q11EdgeS003G002082F02AtanValue
    q11EdgeS003G002082F02AtanMagnitude_exact q11EdgeS003G002082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F02AtanArgument = N3.frac (24636331179974190260909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (24636331179974190260909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24636331179974190260909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F02AtanPositive.lo = N3.frac (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b93dde442be485d
  have hBridge10 : q11EdgeS003G002082F02AtanPositive.hi = N3.frac (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d1383d39d89f9a
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1678985188988 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7988874172023933966907136104488007092707090708289372137293865346738815501654263453792273763706988430052447425425800318076587248167089155547325212888610229843059503964094464 rfl
  have hInt13 : (71479401578979081696874564757719849917556403626487813739784671802529218085365064013459558797996904823454026447023475301885366658218653903318260718908350728937027168858406239 : Int) * 1099511627776 < ((1678985188988 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38820611520890894774281476560146660783990890550126454352317201217035897786932582681038488556553441017205232157598308697355219520439071965115272731639466570156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS003G002082F02AtanPositive.lo) = N3.frac (1678985188988) 1099511627776 := root129_rdn_cert (1678985188988 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1678985188990 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7988891699234254995300277970158422940136846502334818428079213969700704728454674823176856331050393733418783979840981191318207591312925279347861534352838098188546876477800447 rfl
  have hInt17 : (71479401579021654692045891404833725573161396673982574913598549626943372482880455444643981831756331426307302859839873395138012516346191686240480492484988486466190073131827873 : Int) * 1099511627776 ≤ (1678985188990 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38820593993680573745888334694476244936561134756081008061531852594074008560132171311653905989210035713838895603183127824113599177293235841314736410175238701811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS003G002082F02AtanPositive.hi) = N3.frac (1678985188990) 1099511627776 := root129_rup_cert (1678985188990 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082F02AtanValue.lo = N3.frac (419746297247) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G002082F02AtanValue.hi = N3.frac (839492594495) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678985188988 : Int) * 274877906944 = (419746297247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082F02AtanPositive.lo) = q11EdgeS003G002082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678985188990 : Int) * 549755813888 = (839492594495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082F02AtanPositive.hi) = q11EdgeS003G002082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082F02 : EV := ⟨⟨((1755366152671 : Rat) / 549755813888), ((3510732305487 : Rat) / 1099511627776)⟩, ⟨((3489633614635 : Rat) / 2199023255552), ((1744816807347 : Rat) / 1099511627776)⟩, ⟨((419746297247 : Rat) / 274877906944), ((839492594495 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G002082F02AtU_exact : edge q11EdgeS003G002082F02U q11EdgeS003G002082Y = q11EdgeS003G002082F02 := by
  refine q11Edge082_exact q11EdgeS003G002082F02U q11EdgeS003G002082Y q11EdgeS003G002082F02LogArgument q11EdgeS003G002082F02AtanArgument q11EdgeS003G002082F02LogValue q11EdgeS003G002082F02AtanValue q11EdgeS003G002082F02
    q11EdgeS003G002082F02LogArgument_exact q11EdgeS003G002082F02AtanArgument_exact q11EdgeS003G002082F02LogValue_exact q11EdgeS003G002082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F02U = N3.frac (24636331179974190260909) (5044400025523104205000) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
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
  have hInt17 : 0 < (5044400025523104205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5044400025523104204999 rfl
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (24636331179974190260909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24636331179974190260909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082F02LogValue.lo = N3.frac (3489633614635) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082F02LogValue.hi = N3.frac (1744816807347) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3489633614635 : Int) * (2199023255552 : Int) = (3489633614635 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.lo) = N3.frac (3489633614635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1744816807347 : Int) * (1099511627776 : Int) = (1744816807347 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.hi) = N3.frac (1744816807347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082F02AtanValue.lo = N3.frac (419746297247) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G002082F02AtanValue.hi = N3.frac (839492594495) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3489633614635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1290610359083 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.lo) - (1 : Rat)) = N3.frac (1290610359083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24636331179974190260909 : Int) * (1290610359083 : Int) * (11092752966432408500672040796160000 : Int) = (31795904230674198791303925947986447 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.lo) - (1 : Rat))) = N3.frac (31795904230674198791303925947986447) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (419746297247 : Int) * (2166553313756329785287507968 : Int) = (707650787240847060045078125 : Int) * 1008880005104620841 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082F02AtanValue.lo) = N3.frac (707650787240847060045078125) (2166553313756329785287507968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31795904230674198791303925947986447 : Int) * 2166553313756329785287507968 + (707650787240847060045078125 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (35419076261347335738734725947986447 : Int) * 11092752966432408500672040796160000 * 2166553313756329785287507968 := rfl
  have hBridge57 : ((q11EdgeS003G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F02AtanValue.lo)) = N3.frac (35419076261347335738734725947986447) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1744816807347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645305179571 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.hi) - (1 : Rat)) = N3.frac (645305179571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24636331179974190260909 : Int) * (645305179571 : Int) * (5546376483216204250336020398080000 : Int) = (15897952116063871165461201586690039 : Int) * 5044400025523104205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.hi) - (1 : Rat))) = N3.frac (15897952116063871165461201586690039) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (839492594495 : Int) * (4333106627512659570575015936 : Int) = (1415301574483380021292578125 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082F02AtanValue.hi) = N3.frac (1415301574483380021292578125) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15897952116063871165461201586690039 : Int) * 4333106627512659570575015936 + (1415301574483380021292578125 : Int) * 5546376483216204250336020398080000) * (5546376483216204250336020398080000 : Int) = (17709538131402597592715701586690039 : Int) * 5546376483216204250336020398080000 * 4333106627512659570575015936 := rfl
  have hBridge77 : ((q11EdgeS003G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F02AtanValue.hi)) = N3.frac (17709538131402597592715701586690039) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3510732305342 : Int) * 11092752966432408500672040796160000 ≤ (35419076261347335738734725947986447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3730872231166441141173149470031872 rfl
  have hInt80 : (35419076261347335738734725947986447 : Int) * 1099511627776 < ((3510732305342 : Int)+1) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361880735265967359498891326128127 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F02AtanValue.lo))) = N3.frac (3510732305342) 1099511627776 := root129_rdn_cert (3510732305342 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5546376483216204250336020398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3510732305487 : Int)-1) * 5546376483216204250336020398080000 < (17709538131402597592715701586690039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4653929185490949633708868988043263 rfl
  have hInt84 : (17709538131402597592715701586690039 : Int) * 1099511627776 ≤ (3510732305487 : Int) * 5546376483216204250336020398080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892447297725254616627151410036736 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F02AtanValue.hi))) = N3.frac (3510732305487) 1099511627776 := root129_rup_cert (3510732305487 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082F02.g.lo = N3.frac (1755366152671) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3510732305342 : Int) * 549755813888 = (1755366152671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F02AtanValue.lo))) = q11EdgeS003G002082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082F02.g.hi = N3.frac (3510732305487) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3510732305487 : Int) * 1099511627776 = (3510732305487 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F02AtanValue.hi))) = q11EdgeS003G002082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082F02.l.lo = N3.frac (3489633614635) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3489633614635 : Int) * 2199023255552 = (3489633614635 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.lo) = q11EdgeS003G002082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082F02.l.hi = N3.frac (1744816807347) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1744816807347 : Int) * 1099511627776 = (1744816807347 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F02LogValue.hi) = q11EdgeS003G002082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082F02.a.lo = N3.frac (419746297247) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419746297247 : Int) * 274877906944 = (419746297247 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G002082F02AtanValue.lo = q11EdgeS003G002082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082F02.a.hi = N3.frac (839492594495) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839492594495 : Int) * 549755813888 = (839492594495 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G002082F02AtanValue.hi = q11EdgeS003G002082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082F02_exact : edge (q11EdgeS003G002082X + frequencyEdge 2) q11EdgeS003G002082Y = q11EdgeS003G002082F02 := by
  rw [q11EdgeS003G002082F02U_exact]
  exact q11EdgeS003G002082F02AtU_exact

end Li2Lean.P0.Q11Data
end
