/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G012.Coordinates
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
def q11EdgeS001G012082F03U : Rat := ((29559186729414682765221 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082F03LogArgument : Rat := ((873958323746000913487825673699989335007178841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082F03AtanArgument : Rat := ((9853062243138227588407 : Rat) / 153768816950000000000)
theorem q11EdgeS001G012082F03U_exact : q11EdgeS001G012082X + frequencyEdge 3 = q11EdgeS001G012082F03U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 2 + (7 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (29559186729414682765221 : Int) * 5008115926149227645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G012082X + frequencyEdge 3) = N3.frac (29559186729414682765221) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082F03U = N3.frac (29559186729414682765221) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29559186729414682765221 : Int) * 5008115926149227645000 = (29559186729414682765221 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X + frequencyEdge 3) = q11EdgeS001G012082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082F03LogArgument_exact : q11EdgeS001G012082F03U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082F03LogArgument := by
  have hBridge1 : q11EdgeS001G012082F03U = N3.frac (29559186729414682765221) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29559186729414682765221 : Int) * (29559186729414682765221 : Int) * (25081225129749536167070217430032246025000000 : Int) = (873745520104405090022103173699989335007178841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082F03U * q11EdgeS001G012082F03U) = N3.frac (873745520104405090022103173699989335007178841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03U ^ 2) = (q11EdgeS001G012082F03U * q11EdgeS001G012082F03U) := pow_two q11EdgeS001G012082F03U
  have hBridge8 : (q11EdgeS001G012082F03U ^ 2) = N3.frac (873745520104405090022103173699989335007178841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt10 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92261290170000000 : Int) * (92261290170000000 : Int) * (1003249005189981446682808697201289841 : Int) = (8512145663832938628900000000000000 : Int) * 1001623185229845529 * 1001623185229845529 := rfl
  have hBridge14 : (q11EdgeS001G012082Y * q11EdgeS001G012082Y) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G012082Y ^ 2) = (q11EdgeS001G012082Y * q11EdgeS001G012082Y) := pow_two q11EdgeS001G012082Y
  have hBridge16 : (q11EdgeS001G012082Y ^ 2) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := hBridge15.trans hBridge14
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((873745520104405090022103173699989335007178841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (873958323746000913487825673699989335007178841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082F03U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (873958323746000913487825673699989335007178841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082F03LogArgument = N3.frac (873958323746000913487825673699989335007178841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (873958323746000913487825673699989335007178841 : Int) * 25081225129749536167070217430032246025000000 = (873958323746000913487825673699989335007178841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082F03U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082F03AtanArgument_exact : q11EdgeS001G012082F03U / q11EdgeS001G012082Y = q11EdgeS001G012082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G012082F03U = N3.frac (29559186729414682765221) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29559186729414682765221 : Int) * 1001623185229845529 * (153768816950000000000 : Int) = (9853062243138227588407 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082F03U / q11EdgeS001G012082Y) = N3.frac (9853062243138227588407) (153768816950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082F03AtanArgument = N3.frac (9853062243138227588407) (153768816950000000000) := rfl
  have hInt10 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9853062243138227588407 : Int) * 153768816950000000000 = (9853062243138227588407 : Int) * 153768816950000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082F03U / q11EdgeS001G012082Y) = q11EdgeS001G012082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082F03LogK : Int := 5
def q11EdgeS001G012082F03LogDown : Rat := ((1197269239963 : Rat) / 1099511627776)
def q11EdgeS001G012082F03LogUp : Rat := ((299317309991 : Rat) / 274877906944)
def q11EdgeS001G012082F03LogY : Rat := ((97757612187 : Rat) / 2296780867739)
theorem q11EdgeS001G012082F03LogK_exact : logRed q11EdgeS001G012082F03LogArgument = q11EdgeS001G012082F03LogK := by
  have hBridge1 : q11EdgeS001G012082F03LogArgument = N3.frac (873958323746000913487825673699989335007178841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2362929094501900912366823036939467551422761 : Int) * 873958323746000913487825673699989335007178841 + (-82336550143719372317155571674873699155066413 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082F03LogArgument.num = (873958323746000913487825673699989335007178841 : Int) ∧ q11EdgeS001G012082F03LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (2362929094501900912366823036939467551422761) (-82336550143719372317155571674873699155066413) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 873958323746000913487825673699989335007178841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (873958323746000913487825673699989335007178841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 873958323746000913487825673699989335007178841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25081225129749536167070217430032246025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25081225129749536167070217430032246025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25081225129749536167070217430032246025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802599204151985157346246957761031872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (873958323746000913487825673699989335007178841 : Int) * 1 * (802599204151985157346246957761031872800000000 : Int) = (873958323746000913487825673699989335007178841 : Int) * 25081225129749536167070217430032246025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082F03LogArgument / pow2z (5 : Int)) = N3.frac (873958323746000913487825673699989335007178841) (802599204151985157346246957761031872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (802599204151985157346246957761031872800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802599204151985157346246957761031872799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (873958323746000913487825673699989335007178841 : Int) * 3 ≤ (4 : Int) * 802599204151985157346246957761031872800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 588521845369937888921510809944159486178463477 rfl
  have hBridge42 : (q11EdgeS001G012082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (802599204151985157346246957761031872800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802599204151985157346246957761031872799999999 rfl
  have hInt45 : (2 : Int) * 802599204151985157346246957761031872800000000 ≤ (873958323746000913487825673699989335007178841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016676562934032425770983105577904259421536523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G012082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G012082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 873958323746000913487825673699989335007178841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G012082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G012082F03LogDown_exact : rdn (q11EdgeS001G012082F03LogArgument / pow2z q11EdgeS001G012082F03LogK) = q11EdgeS001G012082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogArgument = N3.frac (873958323746000913487825673699989335007178841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802599204151985157346246957761031872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873958323746000913487825673699989335007178841 : Int) * 1 * (802599204151985157346246957761031872800000000 : Int) = (873958323746000913487825673699989335007178841 : Int) * 25081225129749536167070217430032246025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F03LogArgument / pow2z q11EdgeS001G012082F03LogK) = N3.frac (873958323746000913487825673699989335007178841) (802599204151985157346246957761031872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802599204151985157346246957761031872800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197269239963 : Int) * 802599204151985157346246957761031872800000000 ≤ (873958323746000913487825673699989335007178841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393915085784098899747511881708495407055087616 rfl
  have hInt18 : (873958323746000913487825673699989335007178841 : Int) * 1099511627776 < ((1197269239963 : Int)+1) * 802599204151985157346246957761031872800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408684118367886257598735076052536465744912383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082F03LogArgument / pow2z q11EdgeS001G012082F03LogK)) = N3.frac (1197269239963) 1099511627776 := root129_rdn_cert (1197269239963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F03LogDown = N3.frac (1197269239963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197269239963 : Int) * 1099511627776 = (1197269239963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082F03LogArgument / pow2z q11EdgeS001G012082F03LogK)) = q11EdgeS001G012082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F03LogUp_exact : rup (q11EdgeS001G012082F03LogArgument / pow2z q11EdgeS001G012082F03LogK) = q11EdgeS001G012082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogArgument = N3.frac (873958323746000913487825673699989335007178841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802599204151985157346246957761031872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873958323746000913487825673699989335007178841 : Int) * 1 * (802599204151985157346246957761031872800000000 : Int) = (873958323746000913487825673699989335007178841 : Int) * 25081225129749536167070217430032246025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F03LogArgument / pow2z q11EdgeS001G012082F03LogK) = N3.frac (873958323746000913487825673699989335007178841) (802599204151985157346246957761031872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802599204151985157346246957761031872800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197269239964 : Int)-1) * 802599204151985157346246957761031872800000000 < (873958323746000913487825673699989335007178841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393915085784098899747511881708495407055087615 rfl
  have hInt18 : (873958323746000913487825673699989335007178841 : Int) * 1099511627776 ≤ (1197269239964 : Int) * 802599204151985157346246957761031872800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408684118367886257598735076052536465744912384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082F03LogArgument / pow2z q11EdgeS001G012082F03LogK)) = N3.frac (1197269239964) 1099511627776 := root129_rup_cert (1197269239964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F03LogUp = N3.frac (299317309991) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197269239964 : Int) * 274877906944 = (299317309991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082F03LogArgument / pow2z q11EdgeS001G012082F03LogK)) = q11EdgeS001G012082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F03LogY_exact : logCoordinate q11EdgeS001G012082F03LogDown = q11EdgeS001G012082F03LogY := by
  have hBridge1 : q11EdgeS001G012082F03LogDown = N3.frac (1197269239963) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197269239963 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97757612187 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082F03LogDown - (1 : Rat)) = N3.frac (97757612187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197269239963 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296780867739 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082F03LogDown + (1 : Rat)) = N3.frac (2296780867739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97757612187 : Int) * 1099511627776 * (2296780867739 : Int) = (97757612187 : Int) * 1099511627776 * (2296780867739 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082F03LogDown - (1 : Rat)) / (q11EdgeS001G012082F03LogDown + (1 : Rat))) = N3.frac (97757612187) (2296780867739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082F03LogDown = ((q11EdgeS001G012082F03LogDown - (1 : Rat)) / (q11EdgeS001G012082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082F03LogDown = N3.frac (97757612187) (2296780867739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt23 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97757612187 : Int) * 2296780867739 = (97757612187 : Int) * 2296780867739 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082F03LogDown = q11EdgeS001G012082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082F03LogH0 : Rat := ((1573688639242139807244511176012459686028401320893605706433560865516627754555560398807838711059834161943207343196811082507388332 : Rat) / 1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385)
def q11EdgeS001G012082F03LogH1 : Rat := ((298462408406784682914100730036223826855008677491141815174123492822824155414217094402427449657274351489 : Rat) / 894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555)
def q11EdgeS001G012082F03LogH2 : Rat := ((11318021158284254000176749586847572446649677210579195151506172571722628063072 : Rat) / 56516869808225158258774426715841328098961979727895685178208174752908017110985)
def q11EdgeS001G012082F03LogH3 : Rat := ((306537306962491816146950846907654178569545157509575 : Rat) / 2142737510759460901958992354096773805765982021375357)
def q11EdgeS001G012082F03LogH4 : Rat := ((58113234855195586939000052 : Rat) / 522245033086779467286239979)
def q11EdgeS001G012082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F03LogP1 : Rat := ((9556550740503890922969 : Rat) / 5275202354411913810972121)
def q11EdgeS001G012082F03LogP2 : Rat := ((91327662055825465945811265956370550691774961 : Rat) / 27827759879992998726740160442815244230727039238641)
def q11EdgeS001G012082F03LogP3 : Rat := ((872777436448087957821198267614299111269923400731470426535133979209 : Rat) / 146797064436948463009803705755432021036264882410118662800540713643916927561)
def q11EdgeS001G012082F03LogP4 : Rat := ((8340741856583062572899605874177966143729641855883488378076962147960230334149696666551521 : Rat) / 774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881)
def q11EdgeS001G012082F03LogP5 : Rat := ((79708722765880664614869842491054851493070324682105487160057737433797913972440088153288993193795568547080785849 : Rat) / 4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601)
def q11EdgeS001G012082F03LogP6 : Rat := ((761740453572896214060105958856471588271312599458063891689200904558988027730624956453578858588638517540736016964533121772058444265681 : Rat) / 21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721)
theorem q11EdgeS001G012082F03LogH6_exact : hsum (q11EdgeS001G012082F03LogY ^ 2) 6 0 = q11EdgeS001G012082F03LogH6 := by
  have hBridge1 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt2 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge6 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge8 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082F03LogH5_exact : hsum (q11EdgeS001G012082F03LogY ^ 2) 5 1 = q11EdgeS001G012082F03LogH5 := by
  have hBridge1 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt2 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge6 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge8 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9556550740503890922969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5275202354411913810972121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH6)) = q11EdgeS001G012082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 5 0 q11EdgeS001G012082F03LogH6 q11EdgeS001G012082F03LogH5 q11EdgeS001G012082F03LogH6_exact hBridge32
theorem q11EdgeS001G012082F03LogH4_exact : hsum (q11EdgeS001G012082F03LogY ^ 2) 4 2 = q11EdgeS001G012082F03LogH4 := by
  have hBridge1 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt2 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge6 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge8 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogH4 = N3.frac (58113234855195586939000052) (522245033086779467286239979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58027225898531051920693331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9556550740503890922969 : Int) * (1 : Int) * (58027225898531051920693331 : Int) = (9556550740503890922969 : Int) * 5275202354411913810972121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH5) = N3.frac (9556550740503890922969) (58027225898531051920693331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58027225898531051920693331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522245033086779467286239979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58027225898531051920693331 + (9556550740503890922969 : Int) * 9) * (522245033086779467286239979 : Int) = (58113234855195586939000052 : Int) * 9 * 58027225898531051920693331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH5)) = N3.frac (58113234855195586939000052) (522245033086779467286239979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522245033086779467286239979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522245033086779467286239979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58113234855195586939000052 : Int) * 522245033086779467286239979 = (58113234855195586939000052 : Int) * 522245033086779467286239979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH5)) = q11EdgeS001G012082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 4 1 q11EdgeS001G012082F03LogH5 q11EdgeS001G012082F03LogH4 q11EdgeS001G012082F03LogH5_exact hBridge32
theorem q11EdgeS001G012082F03LogH3_exact : hsum (q11EdgeS001G012082F03LogY ^ 2) 3 3 = q11EdgeS001G012082F03LogH3 := by
  have hBridge1 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt2 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge6 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge8 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogH3 = N3.frac (306537306962491816146950846907654178569545157509575) (2142737510759460901958992354096773805765982021375357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F03LogH4 = N3.frac (58113234855195586939000052) (522245033086779467286239979) := rfl
  have hInt19 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522245033086779467286239979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306105358679922985994141764870967686537997431625051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9556550740503890922969 : Int) * (58113234855195586939000052 : Int) * (306105358679922985994141764870967686537997431625051 : Int) = (61706897509832878972726005240927433078246554932 : Int) * 5275202354411913810972121 * 522245033086779467286239979 := rfl
  have hBridge23 : ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH4) = N3.frac (61706897509832878972726005240927433078246554932) (306105358679922985994141764870967686537997431625051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306105358679922985994141764870967686537997431625051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2142737510759460901958992354096773805765982021375357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306105358679922985994141764870967686537997431625051 + (61706897509832878972726005240927433078246554932 : Int) * 7) * (2142737510759460901958992354096773805765982021375357 : Int) = (306537306962491816146950846907654178569545157509575 : Int) * 7 * 306105358679922985994141764870967686537997431625051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH4)) = N3.frac (306537306962491816146950846907654178569545157509575) (2142737510759460901958992354096773805765982021375357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2142737510759460901958992354096773805765982021375357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2142737510759460901958992354096773805765982021375357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306537306962491816146950846907654178569545157509575 : Int) * 2142737510759460901958992354096773805765982021375357 = (306537306962491816146950846907654178569545157509575 : Int) * 2142737510759460901958992354096773805765982021375357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH4)) = q11EdgeS001G012082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 3 2 q11EdgeS001G012082F03LogH4 q11EdgeS001G012082F03LogH3 q11EdgeS001G012082F03LogH4_exact hBridge32
theorem q11EdgeS001G012082F03LogH2_exact : hsum (q11EdgeS001G012082F03LogY ^ 2) 2 4 = q11EdgeS001G012082F03LogH2 := by
  have hBridge1 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt2 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge6 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge8 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogH2 = N3.frac (11318021158284254000176749586847572446649677210579195151506172571722628063072) (56516869808225158258774426715841328098961979727895685178208174752908017110985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F03LogH3 = N3.frac (306537306962491816146950846907654178569545157509575) (2142737510759460901958992354096773805765982021375357) := rfl
  have hInt19 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2142737510759460901958992354096773805765982021375357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11303373961645031651754885343168265619792395945579137035641634950581603422197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9556550740503890922969 : Int) * (306537306962491816146950846907654178569545157509575 : Int) * (11303373961645031651754885343168265619792395945579137035641634950581603422197 : Int) = (2929439327844469684372848735861365371456253000011623172907524228204928175 : Int) * 5275202354411913810972121 * 2142737510759460901958992354096773805765982021375357 := rfl
  have hBridge23 : ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH3) = N3.frac (2929439327844469684372848735861365371456253000011623172907524228204928175) (11303373961645031651754885343168265619792395945579137035641634950581603422197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11303373961645031651754885343168265619792395945579137035641634950581603422197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56516869808225158258774426715841328098961979727895685178208174752908017110985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11303373961645031651754885343168265619792395945579137035641634950581603422197 + (2929439327844469684372848735861365371456253000011623172907524228204928175 : Int) * 5) * (56516869808225158258774426715841328098961979727895685178208174752908017110985 : Int) = (11318021158284254000176749586847572446649677210579195151506172571722628063072 : Int) * 5 * 11303373961645031651754885343168265619792395945579137035641634950581603422197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH3)) = N3.frac (11318021158284254000176749586847572446649677210579195151506172571722628063072) (56516869808225158258774426715841328098961979727895685178208174752908017110985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56516869808225158258774426715841328098961979727895685178208174752908017110985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56516869808225158258774426715841328098961979727895685178208174752908017110985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11318021158284254000176749586847572446649677210579195151506172571722628063072 : Int) * 56516869808225158258774426715841328098961979727895685178208174752908017110985 = (11318021158284254000176749586847572446649677210579195151506172571722628063072 : Int) * 56516869808225158258774426715841328098961979727895685178208174752908017110985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH3)) = q11EdgeS001G012082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 2 3 q11EdgeS001G012082F03LogH3 q11EdgeS001G012082F03LogH2 q11EdgeS001G012082F03LogH3_exact hBridge32
theorem q11EdgeS001G012082F03LogH1_exact : hsum (q11EdgeS001G012082F03LogY ^ 2) 1 5 = q11EdgeS001G012082F03LogH1 := by
  have hBridge1 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt2 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge6 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge8 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogH1 = N3.frac (298462408406784682914100730036223826855008677491141815174123492822824155414217094402427449657274351489) (894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F03LogH2 = N3.frac (11318021158284254000176749586847572446649677210579195151506172571722628063072) (56516869808225158258774426715841328098961979727895685178208174752908017110985) := rfl
  have hInt19 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56516869808225158258774426715841328098961979727895685178208174752908017110985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298137924676340962635630627237473052188896623703229471746277966617961679816081410215392718704797849185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9556550740503890922969 : Int) * (11318021158284254000176749586847572446649677210579195151506172571722628063072 : Int) * (298137924676340962635630627237473052188896623703229471746277966617961679816081410215392718704797849185 : Int) = (108161243481240092823367599583591555370684595970781142615175401620825199378561395678243650825500768 : Int) * 5275202354411913810972121 * 56516869808225158258774426715841328098961979727895685178208174752908017110985 := rfl
  have hBridge23 : ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH2) = N3.frac (108161243481240092823367599583591555370684595970781142615175401620825199378561395678243650825500768) (298137924676340962635630627237473052188896623703229471746277966617961679816081410215392718704797849185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298137924676340962635630627237473052188896623703229471746277966617961679816081410215392718704797849185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298137924676340962635630627237473052188896623703229471746277966617961679816081410215392718704797849185 + (108161243481240092823367599583591555370684595970781142615175401620825199378561395678243650825500768 : Int) * 3) * (894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555 : Int) = (298462408406784682914100730036223826855008677491141815174123492822824155414217094402427449657274351489 : Int) * 3 * 298137924676340962635630627237473052188896623703229471746277966617961679816081410215392718704797849185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH2)) = N3.frac (298462408406784682914100730036223826855008677491141815174123492822824155414217094402427449657274351489) (894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298462408406784682914100730036223826855008677491141815174123492822824155414217094402427449657274351489 : Int) * 894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555 = (298462408406784682914100730036223826855008677491141815174123492822824155414217094402427449657274351489 : Int) * 894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH2)) = q11EdgeS001G012082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 1 4 q11EdgeS001G012082F03LogH2 q11EdgeS001G012082F03LogH1 q11EdgeS001G012082F03LogH2_exact hBridge32
theorem q11EdgeS001G012082F03LogH0_exact : hsum (q11EdgeS001G012082F03LogY ^ 2) 0 6 = q11EdgeS001G012082F03LogH0 := by
  have hBridge1 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt2 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge6 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge8 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F03LogH0 = N3.frac (1573688639242139807244511176012459686028401320893605706433560865516627754555560398807838711059834161943207343196811082507388332) (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F03LogH1 = N3.frac (298462408406784682914100730036223826855008677491141815174123492822824155414217094402427449657274351489) (894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555) := rfl
  have hInt19 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9556550740503890922969 : Int) * (298462408406784682914100730036223826855008677491141815174123492822824155414217094402427449657274351489 : Int) * (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 : Int) = (950757050024144293655686682245817753579818191500610742762909532919034655852563430297675217340504840409029269185547709816947 : Int) * 5275202354411913810972121 * 894413774029022887906891881712419156566689871109688415238833899853885039448244230646178156114393547555 := rfl
  have hBridge23 : ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH1) = N3.frac (950757050024144293655686682245817753579818191500610742762909532919034655852563430297675217340504840409029269185547709816947) (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 + (950757050024144293655686682245817753579818191500610742762909532919034655852563430297675217340504840409029269185547709816947 : Int) * 1) * (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 : Int) = (1573688639242139807244511176012459686028401320893605706433560865516627754555560398807838711059834161943207343196811082507388332 : Int) * 1 * 1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH1)) = N3.frac (1573688639242139807244511176012459686028401320893605706433560865516627754555560398807838711059834161943207343196811082507388332) (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1573688639242139807244511176012459686028401320893605706433560865516627754555560398807838711059834161943207343196811082507388332 : Int) * 1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 = (1573688639242139807244511176012459686028401320893605706433560865516627754555560398807838711059834161943207343196811082507388332 : Int) * 1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F03LogY ^ 2) * q11EdgeS001G012082F03LogH1)) = q11EdgeS001G012082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 0 5 q11EdgeS001G012082F03LogH1 q11EdgeS001G012082F03LogH0 q11EdgeS001G012082F03LogH1_exact hBridge32
theorem q11EdgeS001G012082F03LogP0_exact : (q11EdgeS001G012082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F03LogP0 := by
  have hBridge1 : q11EdgeS001G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082F03LogP1_exact : (q11EdgeS001G012082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F03LogP1 := by
  have hBridge1 : q11EdgeS001G012082F03LogP1 = N3.frac (9556550740503890922969) (5275202354411913810972121) := rfl
  have hBridge2 : q11EdgeS001G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt4 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge8 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge10 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9556550740503890922969 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 1 * 5275202354411913810972121 := rfl
  have hBridge15 : (q11EdgeS001G012082F03LogP0 * (q11EdgeS001G012082F03LogY ^ 2)) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9556550740503890922969 : Int) * 5275202354411913810972121 = (9556550740503890922969 : Int) * 5275202354411913810972121 := rfl
  have hBridge19 : (q11EdgeS001G012082F03LogP0 * (q11EdgeS001G012082F03LogY ^ 2)) = q11EdgeS001G012082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 0 q11EdgeS001G012082F03LogP0 q11EdgeS001G012082F03LogP1 q11EdgeS001G012082F03LogP0_exact hBridge19
theorem q11EdgeS001G012082F03LogP2_exact : (q11EdgeS001G012082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F03LogP2 := by
  have hBridge1 : q11EdgeS001G012082F03LogP2 = N3.frac (91327662055825465945811265956370550691774961) (27827759879992998726740160442815244230727039238641) := rfl
  have hBridge2 : q11EdgeS001G012082F03LogP1 = N3.frac (9556550740503890922969) (5275202354411913810972121) := rfl
  have hBridge3 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt4 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge8 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge10 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge9.trans hBridge8
  have hInt11 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27827759879992998726740160442815244230727039238641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9556550740503890922969 : Int) * (9556550740503890922969 : Int) * (27827759879992998726740160442815244230727039238641 : Int) = (91327662055825465945811265956370550691774961 : Int) * 5275202354411913810972121 * 5275202354411913810972121 := rfl
  have hBridge15 : (q11EdgeS001G012082F03LogP1 * (q11EdgeS001G012082F03LogY ^ 2)) = N3.frac (91327662055825465945811265956370550691774961) (27827759879992998726740160442815244230727039238641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27827759879992998726740160442815244230727039238641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27827759879992998726740160442815244230727039238641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91327662055825465945811265956370550691774961 : Int) * 27827759879992998726740160442815244230727039238641 = (91327662055825465945811265956370550691774961 : Int) * 27827759879992998726740160442815244230727039238641 := rfl
  have hBridge19 : (q11EdgeS001G012082F03LogP1 * (q11EdgeS001G012082F03LogY ^ 2)) = q11EdgeS001G012082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 1 q11EdgeS001G012082F03LogP1 q11EdgeS001G012082F03LogP2 q11EdgeS001G012082F03LogP1_exact hBridge19
theorem q11EdgeS001G012082F03LogP3_exact : (q11EdgeS001G012082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F03LogP3 := by
  have hBridge1 : q11EdgeS001G012082F03LogP3 = N3.frac (872777436448087957821198267614299111269923400731470426535133979209) (146797064436948463009803705755432021036264882410118662800540713643916927561) := rfl
  have hBridge2 : q11EdgeS001G012082F03LogP2 = N3.frac (91327662055825465945811265956370550691774961) (27827759879992998726740160442815244230727039238641) := rfl
  have hBridge3 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt4 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge8 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge10 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge9.trans hBridge8
  have hInt11 : (27827759879992998726740160442815244230727039238641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146797064436948463009803705755432021036264882410118662800540713643916927561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91327662055825465945811265956370550691774961 : Int) * (9556550740503890922969 : Int) * (146797064436948463009803705755432021036264882410118662800540713643916927561 : Int) = (872777436448087957821198267614299111269923400731470426535133979209 : Int) * 27827759879992998726740160442815244230727039238641 * 5275202354411913810972121 := rfl
  have hBridge15 : (q11EdgeS001G012082F03LogP2 * (q11EdgeS001G012082F03LogY ^ 2)) = N3.frac (872777436448087957821198267614299111269923400731470426535133979209) (146797064436948463009803705755432021036264882410118662800540713643916927561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146797064436948463009803705755432021036264882410118662800540713643916927561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146797064436948463009803705755432021036264882410118662800540713643916927561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (872777436448087957821198267614299111269923400731470426535133979209 : Int) * 146797064436948463009803705755432021036264882410118662800540713643916927561 = (872777436448087957821198267614299111269923400731470426535133979209 : Int) * 146797064436948463009803705755432021036264882410118662800540713643916927561 := rfl
  have hBridge19 : (q11EdgeS001G012082F03LogP2 * (q11EdgeS001G012082F03LogY ^ 2)) = q11EdgeS001G012082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 2 q11EdgeS001G012082F03LogP2 q11EdgeS001G012082F03LogP3 q11EdgeS001G012082F03LogP2_exact hBridge19
theorem q11EdgeS001G012082F03LogP4_exact : (q11EdgeS001G012082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F03LogP4 := by
  have hBridge1 : q11EdgeS001G012082F03LogP4 = N3.frac (8340741856583062572899605874177966143729641855883488378076962147960230334149696666551521) (774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881) := rfl
  have hBridge2 : q11EdgeS001G012082F03LogP3 = N3.frac (872777436448087957821198267614299111269923400731470426535133979209) (146797064436948463009803705755432021036264882410118662800540713643916927561) := rfl
  have hBridge3 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt4 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge8 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge10 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge9.trans hBridge8
  have hInt11 : (146797064436948463009803705755432021036264882410118662800540713643916927561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872777436448087957821198267614299111269923400731470426535133979209 : Int) * (9556550740503890922969 : Int) * (774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881 : Int) = (8340741856583062572899605874177966143729641855883488378076962147960230334149696666551521 : Int) * 146797064436948463009803705755432021036264882410118662800540713643916927561 * 5275202354411913810972121 := rfl
  have hBridge15 : (q11EdgeS001G012082F03LogP3 * (q11EdgeS001G012082F03LogY ^ 2)) = N3.frac (8340741856583062572899605874177966143729641855883488378076962147960230334149696666551521) (774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8340741856583062572899605874177966143729641855883488378076962147960230334149696666551521 : Int) * 774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881 = (8340741856583062572899605874177966143729641855883488378076962147960230334149696666551521 : Int) * 774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881 := rfl
  have hBridge19 : (q11EdgeS001G012082F03LogP3 * (q11EdgeS001G012082F03LogY ^ 2)) = q11EdgeS001G012082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 3 q11EdgeS001G012082F03LogP3 q11EdgeS001G012082F03LogP4 q11EdgeS001G012082F03LogP3_exact hBridge19
theorem q11EdgeS001G012082F03LogP5_exact : (q11EdgeS001G012082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F03LogP5 := by
  have hBridge1 : q11EdgeS001G012082F03LogP5 = N3.frac (79708722765880664614869842491054851493070324682105487160057737433797913972440088153288993193795568547080785849) (4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601) := rfl
  have hBridge2 : q11EdgeS001G012082F03LogP4 = N3.frac (8340741856583062572899605874177966143729641855883488378076962147960230334149696666551521) (774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881) := rfl
  have hBridge3 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt4 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge8 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge10 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge9.trans hBridge8
  have hInt11 : (774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8340741856583062572899605874177966143729641855883488378076962147960230334149696666551521 : Int) * (9556550740503890922969 : Int) * (4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601 : Int) = (79708722765880664614869842491054851493070324682105487160057737433797913972440088153288993193795568547080785849 : Int) * 774384219938547954897741888928501434256874347281115511029293419786913454067743922637383684947526881 * 5275202354411913810972121 := rfl
  have hBridge15 : (q11EdgeS001G012082F03LogP4 * (q11EdgeS001G012082F03LogY ^ 2)) = N3.frac (79708722765880664614869842491054851493070324682105487160057737433797913972440088153288993193795568547080785849) (4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79708722765880664614869842491054851493070324682105487160057737433797913972440088153288993193795568547080785849 : Int) * 4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601 = (79708722765880664614869842491054851493070324682105487160057737433797913972440088153288993193795568547080785849 : Int) * 4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601 := rfl
  have hBridge19 : (q11EdgeS001G012082F03LogP4 * (q11EdgeS001G012082F03LogY ^ 2)) = q11EdgeS001G012082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 4 q11EdgeS001G012082F03LogP4 q11EdgeS001G012082F03LogP5 q11EdgeS001G012082F03LogP4_exact hBridge19
theorem q11EdgeS001G012082F03LogP6_exact : (q11EdgeS001G012082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F03LogP6 := by
  have hBridge1 : q11EdgeS001G012082F03LogP6 = N3.frac (761740453572896214060105958856471588271312599458063891689200904558988027730624956453578858588638517540736016964533121772058444265681) (21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721) := rfl
  have hBridge2 : q11EdgeS001G012082F03LogP5 = N3.frac (79708722765880664614869842491054851493070324682105487160057737433797913972440088153288993193795568547080785849) (4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601) := rfl
  have hBridge3 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hInt4 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge8 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge10 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge9.trans hBridge8
  have hInt11 : (4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79708722765880664614869842491054851493070324682105487160057737433797913972440088153288993193795568547080785849 : Int) * (9556550740503890922969 : Int) * (21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721 : Int) = (761740453572896214060105958856471588271312599458063891689200904558988027730624956453578858588638517540736016964533121772058444265681 : Int) * 4085033460239261462210014258000555502012523383641831417378695989568074597142098273707898794396087421046229386825001389084601 * 5275202354411913810972121 := rfl
  have hBridge15 : (q11EdgeS001G012082F03LogP5 * (q11EdgeS001G012082F03LogY ^ 2)) = N3.frac (761740453572896214060105958856471588271312599458063891689200904558988027730624956453578858588638517540736016964533121772058444265681) (21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (761740453572896214060105958856471588271312599458063891689200904558988027730624956453578858588638517540736016964533121772058444265681 : Int) * 21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721 = (761740453572896214060105958856471588271312599458063891689200904558988027730624956453578858588638517540736016964533121772058444265681 : Int) * 21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721 := rfl
  have hBridge19 : (q11EdgeS001G012082F03LogP5 * (q11EdgeS001G012082F03LogY ^ 2)) = q11EdgeS001G012082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03LogY ^ 2) 5 q11EdgeS001G012082F03LogP5 q11EdgeS001G012082F03LogP6 q11EdgeS001G012082F03LogP5_exact hBridge19
def q11EdgeS001G012082F03LogPositive : QI := ⟨((244016891993 : Rat) / 68719476736), ((1952135135945 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082F03LogPositive_exact : logPos q11EdgeS001G012082F03LogArgument q11EdgeS001G012082F03LogK = q11EdgeS001G012082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082F03LogArgument q11EdgeS001G012082F03LogK q11EdgeS001G012082F03LogDown q11EdgeS001G012082F03LogUp q11EdgeS001G012082F03LogY q11EdgeS001G012082F03LogH0 q11EdgeS001G012082F03LogP6 q11EdgeS001G012082F03LogPositive
    q11EdgeS001G012082F03LogDown_exact q11EdgeS001G012082F03LogUp_exact q11EdgeS001G012082F03LogY_exact q11EdgeS001G012082F03LogH0_exact q11EdgeS001G012082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F03LogDown = N3.frac (1197269239963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082F03LogUp = N3.frac (299317309991) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G012082F03LogY = N3.frac (97757612187) (2296780867739) := rfl
  have hBridge7 : q11EdgeS001G012082F03LogH0 = N3.frac (1573688639242139807244511176012459686028401320893605706433560865516627754555560398807838711059834161943207343196811082507388332) (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385) := rfl
  have hBridge8 : q11EdgeS001G012082F03LogP6 = N3.frac (761740453572896214060105958856471588271312599458063891689200904558988027730624956453578858588638517540736016964533121772058444265681) (21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197269239963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197269239962 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296780867739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296780867738 rfl
  have hInt15 : (0 : Int) * 2296780867739 ≤ (97757612187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97757612187 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G012082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97757612187 : Int) * (1573688639242139807244511176012459686028401320893605706433560865516627754555560398807838711059834161943207343196811082507388332 : Int) * (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 : Int) = (153840043698120852864643856629013331066736238595515646937622213972634557429883096011111753851433215755778217775164470618860928121864802084 : Int) * 2296780867739 * 1572737882192115662950855489330213868274821502702105095690797955983708719899707835377541035842493657102798313927625534797571385 := rfl
  have hBridge21 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0) = N3.frac (153840043698120852864643856629013331066736238595515646937622213972634557429883096011111753851433215755778217775164470618860928121864802084) (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (153840043698120852864643856629013331066736238595515646937622213972634557429883096011111753851433215755778217775164470618860928121864802084 : Int) * (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 : Int) = (307680087396241705729287713258026662133472477191031293875244427945269114859766192022223507702866431511556435550328941237721856243729604168 : Int) * 1 * 3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) = N3.frac (307680087396241705729287713258026662133472477191031293875244427945269114859766192022223507702866431511556435550328941237721856243729604168) (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49494199394468780869931732516442756174358141094750322072167778120313432218638201263537635569284548169336317654937527734161178829935943216625282184450491462151819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97757612187 : Int) * (761740453572896214060105958856471588271312599458063891689200904558988027730624956453578858588638517540736016964533121772058444265681 : Int) * (49494199394468780869931732516442756174358141094750322072167778120313432218638201263537635569284548169336317654937527734161178829935943216625282184450491462151819 : Int) = (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347 : Int) * 2296780867739 * 21549378127305599169227533769064442802596508160319633375669168292359306235279899671711167085357819507322153706806569346448288783533591585598121408721 := rfl
  have hBridge31 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) = N3.frac (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347) (49494199394468780869931732516442756174358141094750322072167778120313432218638201263537635569284548169336317654937527734161178829935943216625282184450491462151819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296780867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97757612187 : Int) * (97757612187 : Int) * (5275202354411913810972121 : Int) = (9556550740503890922969 : Int) * 2296780867739 * 2296780867739 := rfl
  have hBridge36 : (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) = N3.frac (9556550740503890922969) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G012082F03LogY ^ 2) = (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogY) := pow_two q11EdgeS001G012082F03LogY
  have hBridge38 : (q11EdgeS001G012082F03LogY ^ 2) = N3.frac (9556550740503890922969) (5275202354411913810972121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5275202354411913810972121 - (9556550740503890922969 : Int) * 1) * (5275202354411913810972121 : Int) = (5265645803671409920049152 : Int) * 1 * 5275202354411913810972121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2)) = N3.frac (5265645803671409920049152) (5275202354411913810972121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49494199394468780869931732516442756174358141094750322072167778120313432218638201263537635569284548169336317654937527734161178829935943216625282184450491462151819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5275202354411913810972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49404535757683687759698758356198907579477670628105803903735525605362551669475744515358344297224776207117364004701231513445150699472419467919817701882130363056128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5265645803671409920049152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347 : Int) * 5275202354411913810972121 * (49404535757683687759698758356198907579477670628105803903735525605362551669475744515358344297224776207117364004701231513445150699472419467919817701882130363056128 : Int) = (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347 : Int) * 49494199394468780869931732516442756174358141094750322072167778120313432218638201263537635569284548169336317654937527734161178829935943216625282184450491462151819 * (5265645803671409920049152 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))) = N3.frac (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347) (49404535757683687759698758356198907579477670628105803903735525605362551669475744515358344297224776207117364004701231513445150699472419467919817701882130363056128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49404535757683687759698758356198907579477670628105803903735525605362551669475744515358344297224776207117364004701231513445150699472419467919817701882130363056128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347 : Int) * (24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064 : Int) = (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347 : Int) * 1 * 49404535757683687759698758356198907579477670628105803903735525605362551669475744515358344297224776207117364004701231513445150699472419467919817701882130363056128 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2)))) = N3.frac (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347) (24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G012082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G012082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G012082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G012082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((299317309991 : Int) * 1099511627776 - (1197269239963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G012082F03LogUp - q11EdgeS001G012082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197269239963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197269239963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197269239963 : Int) = (1 : Int) * 1099511627776 * (1197269239963 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G012082F03LogUp - q11EdgeS001G012082F03LogDown) / q11EdgeS001G012082F03LogDown) = N3.frac (1) (1197269239963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((307680087396241705729287713258026662133472477191031293875244427945269114859766192022223507702866431511556435550328941237721856243729604168 : Int) * 24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064 - (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347 : Int) * 3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515) * (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) = (810067180535636370643823601249793461562365084702753641039826294694868701891257218680219323075156938267696581067708461103936244400394205020231294028226253322109173 : Int) * 3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 * 24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) = N3.frac (810067180535636370643823601249793461562365084702753641039826294694868701891257218680219323075156938267696581067708461103936244400394205020231294028226253322109173) (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G012082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((810067180535636370643823601249793461562365084702753641039826294694868701891257218680219323075156938267696581067708461103936244400394205020231294028226253322109173 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640) * (181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 : Int) = (644121337849100238343546881534513127682598052508879985824042318000993177440216053271220778696964092993653422179810437941494332758136757527994752839690119332686195903520543260513 : Int) * 9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) + ((q11EdgeS001G012082F03LogK : Rat) * L2.lo)) = N3.frac (644121337849100238343546881534513127682598052508879985824042318000993177440216053271220778696964092993653422179810437941494332758136757527994752839690119332686195903520543260513) (181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((307680087396241705729287713258026662133472477191031293875244427945269114859766192022223507702866431511556435550328941237721856243729604168 : Int) * 24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064 + (74465927847528666628488375034018727521410914835268276293620874363807151880066436196132724926130238362077868520961881851709335607222997191454347 : Int) * 3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515) * (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) = (810067180535636427982588043846866765498413860897173832526230717851441447979330478811726270726312809289894774187991999903895005541043230836419711589934090741956363 : Int) * 3612234277787204567856519124096240064286696373901476874902684558981590041038671859191006062974403482690168632187797905056219945350096048515 * 24702267878841843879849379178099453789738835314052901951867762802681275834737872257679172148612388103558682002350615756722575349736209733959908850941065181528064 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) = N3.frac (810067180535636427982588043846866765498413860897173832526230717851441447979330478811726270726312809289894774187991999903895005541043230836419711589934090741956363) (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197269239963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((810067180535636427982588043846866765498413860897173832526230717851441447979330478811726270726312809289894774187991999903895005541043230836419711589934090741956363 : Int) * 1197269239963 + (1 : Int) * 9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640) * (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) = (810067180543579815163944189954364013477110522213104097355050496976590792421406696305404552201641263975494917262942541408392487746469805022230435326935436977061643 : Int) * 9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 * 1197269239963 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) + ((q11EdgeS001G012082F03LogUp - q11EdgeS001G012082F03LogDown) / q11EdgeS001G012082F03LogDown)) = N3.frac (810067180543579815163944189954364013477110522213104097355050496976590792421406696305404552201641263975494917262942541408392487746469805022230435326935436977061643) (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G012082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((810067180543579815163944189954364013477110522213104097355050496976590792421406696305404552201641263975494917262942541408392487746469805022230435326935436977061643 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640) * (181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 : Int) = (644121337849251747524906600894318065071656270366778543579712321134028339923192869849520237870325961466779466311686676333443160619934100502346446924753126446959749647608936480927 : Int) * 9510373133354109893742010983568289709049451595910367251469088679032291196374080819206481277215769419870092570904987066338191509648440747574564907612310094888304640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) + ((q11EdgeS001G012082F03LogUp - q11EdgeS001G012082F03LogDown) / q11EdgeS001G012082F03LogDown)) + ((q11EdgeS001G012082F03LogK : Rat) * L2.hi)) = N3.frac (644121337849251747524906600894318065071656270366778543579712321134028339923192869849520237870325961466779466311686676333443160619934100502346446924753126446959749647608936480927) (181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904270271888 : Int) * 181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 ≤ (644121337849100238343546881534513127682598052508879985824042318000993177440216053271220778696964092993653422179810437941494332758136757527994752839690119332686195903520543260513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23112835077593862591173165990273060274220890840128600439596293511782220305465920935028321943472994934577516678727617599850488384221153656295469576685256158695569422475054809088 rfl
  have hInt114 : (644121337849100238343546881534513127682598052508879985824042318000993177440216053271220778696964092993653422179810437941494332758136757527994752839690119332686195903520543260513 : Int) * 1099511627776 < ((3904270271888 : Int)+1) * 181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158283136856803069891393877000760297518622958263996751494247103228793402183968909143220298608890771160967156686006785368330959782596334967792148442653544174104430577524945190911 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) + ((q11EdgeS001G012082F03LogK : Rat) * L2.lo))) = N3.frac (3904270271888) 1099511627776 := root129_rdn_cert (3904270271888 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904270271890 : Int)-1) * 181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 < (644121337849251747524906600894318065071656270366778543579712321134028339923192869849520237870325961466779466311686676333443160619934100502346446924753126446959749647608936480927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8302969763031160406273457484404231049052138355477686804264277873692083892652004540343084566741723497888526621473629851687178978592246803025811293729976736744136428234947428351 rfl
  have hInt118 : (644121337849251747524906600894318065071656270366778543579712321134028339923192869849520237870325961466779466311686676333443160619934100502346446924753126446959749647608936480927 : Int) * 1099511627776 ≤ (3904270271890 : Int) * 181395971934396932482567042991033357792843849104125351933843396740575622489434830078248620552363766095544673364734402968181448166817488624087618019338800332800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173093002171365772076293585506629126743791710748647665129579118866883538596782825537905535985622042597656146743260773116494269188225241821061806725608823596055863571765052571648 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) + ((q11EdgeS001G012082F03LogUp - q11EdgeS001G012082F03LogDown) / q11EdgeS001G012082F03LogDown)) + ((q11EdgeS001G012082F03LogK : Rat) * L2.hi))) = N3.frac (3904270271890) 1099511627776 := root129_rup_cert (3904270271890 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G012082F03LogPositive.lo = N3.frac (244016891993) (68719476736) := rfl
  have hBridge121 : q11EdgeS001G012082F03LogPositive.hi = N3.frac (1952135135945) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904270271888 : Int) * 68719476736 = (244016891993 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) + ((q11EdgeS001G012082F03LogK : Rat) * L2.lo))) = q11EdgeS001G012082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904270271890 : Int) * 549755813888 = (1952135135945 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F03LogY * q11EdgeS001G012082F03LogP6) / ((1 : Rat) - (q11EdgeS001G012082F03LogY ^ 2))))) + ((q11EdgeS001G012082F03LogUp - q11EdgeS001G012082F03LogDown) / q11EdgeS001G012082F03LogDown)) + ((q11EdgeS001G012082F03LogK : Rat) * L2.hi))) = q11EdgeS001G012082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G012082F03LogValue : QI := ⟨((244016891993 : Rat) / 68719476736), ((1952135135945 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082F03LogValue_exact : logI q11EdgeS001G012082F03LogArgument = q11EdgeS001G012082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082F03LogArgument q11EdgeS001G012082F03LogK q11EdgeS001G012082F03LogPositive q11EdgeS001G012082F03LogValue q11EdgeS001G012082F03LogK_exact q11EdgeS001G012082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F03LogArgument = N3.frac (873958323746000913487825673699989335007178841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (873958323746000913487825673699989335007178841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873958323746000913487825673699989335007178840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F03LogPositive.lo = N3.frac (244016891993) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G012082F03LogPositive.hi = N3.frac (1952135135945) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G012082F03LogValue.lo = N3.frac (244016891993) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G012082F03LogValue.hi = N3.frac (1952135135945) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (244016891993 : Int) * 68719476736 = (244016891993 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G012082F03LogPositive.lo = q11EdgeS001G012082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952135135945 : Int) * 549755813888 = (1952135135945 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G012082F03LogPositive.hi = q11EdgeS001G012082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082F03AtanMagnitude : Rat := ((9853062243138227588407 : Rat) / 153768816950000000000)
def q11EdgeS001G012082F03AtanReduced : Rat := ((153768816950000000000 : Rat) / 9853062243138227588407)
def q11EdgeS001G012082F03AtanRatio : Rat := ((153768816950000000000 : Rat) / 9853062243138227588407)
def q11EdgeS001G012082F03AtanDown : Rat := ((17159193563 : Rat) / 1099511627776)
def q11EdgeS001G012082F03AtanUp : Rat := ((4289798391 : Rat) / 274877906944)
def q11EdgeS001G012082F03AtanIndex : Nat := 0
theorem q11EdgeS001G012082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082F03AtanArgument = q11EdgeS001G012082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082F03AtanArgument = N3.frac (9853062243138227588407) (153768816950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt5 : (0 : Int) * 153768816950000000000 ≤ (9853062243138227588407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9853062243138227588407 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082F03AtanMagnitude = N3.frac (9853062243138227588407) (153768816950000000000) := rfl
  have hInt8 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9853062243138227588407 : Int) * 153768816950000000000 = (9853062243138227588407 : Int) * 153768816950000000000 := rfl
  have hBridge11 : q11EdgeS001G012082F03AtanArgument = q11EdgeS001G012082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082F03AtanMagnitude = q11EdgeS001G012082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G012082F03AtanMagnitude = N3.frac (9853062243138227588407) (153768816950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt5 : (1 : Int) * 153768816950000000000 < (9853062243138227588407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9699293426188227588406 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 153768816950000000000 * (9853062243138227588407 : Int) = (153768816950000000000 : Int) * 1 * (9853062243138227588407 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082F03AtanMagnitude) = N3.frac (153768816950000000000) (9853062243138227588407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082F03AtanReduced = N3.frac (153768816950000000000) (9853062243138227588407) := rfl
  have hInt14 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (153768816950000000000 : Int) * 9853062243138227588407 = (153768816950000000000 : Int) * 9853062243138227588407 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082F03AtanMagnitude) = q11EdgeS001G012082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082F03AtanIndex_exact : atIdx q11EdgeS001G012082F03AtanReduced = q11EdgeS001G012082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G012082F03AtanReduced = N3.frac (153768816950000000000) (9853062243138227588407) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9853062243138227588407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9853062243138227588406 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (153768816950000000000 : Int) * 8 < (1 : Int) * 9853062243138227588407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8622911707538227588406 rfl
  have hBridge13 : q11EdgeS001G012082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082F03AtanIndex]
theorem q11EdgeS001G012082F03AtanRatio_exact : (q11EdgeS001G012082F03AtanReduced - (q11EdgeS001G012082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082F03AtanReduced * ((q11EdgeS001G012082F03AtanIndex : Rat) / 4)) = q11EdgeS001G012082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G012082F03AtanReduced = N3.frac (153768816950000000000) (9853062243138227588407) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((153768816950000000000 : Int) * 1 - (0 : Int) * 9853062243138227588407) * (9853062243138227588407 : Int) = (153768816950000000000 : Int) * 9853062243138227588407 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082F03AtanReduced - ((q11EdgeS001G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (153768816950000000000) (9853062243138227588407) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153768816950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9853062243138227588407 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082F03AtanReduced * ((q11EdgeS001G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082F03AtanReduced * ((q11EdgeS001G012082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (153768816950000000000 : Int) * 1 * (9853062243138227588407 : Int) = (153768816950000000000 : Int) * 9853062243138227588407 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F03AtanReduced - ((q11EdgeS001G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F03AtanReduced * ((q11EdgeS001G012082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (153768816950000000000) (9853062243138227588407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082F03AtanRatio = N3.frac (153768816950000000000) (9853062243138227588407) := rfl
  have hInt35 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9853062243138227588407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (153768816950000000000 : Int) * 9853062243138227588407 = (153768816950000000000 : Int) * 9853062243138227588407 := rfl
  have hBridge38 : ((q11EdgeS001G012082F03AtanReduced - ((q11EdgeS001G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F03AtanReduced * ((q11EdgeS001G012082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082F03AtanDown_exact : rdn q11EdgeS001G012082F03AtanRatio = q11EdgeS001G012082F03AtanDown := by
  have hBridge1 : q11EdgeS001G012082F03AtanRatio = N3.frac (153768816950000000000) (9853062243138227588407) := rfl
  have hInt2 : 0 < (9853062243138227588407 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17159193563 : Int) * 9853062243138227588407 ≤ (153768816950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7588463848977592175859 rfl
  have hInt4 : (153768816950000000000 : Int) * 1099511627776 < ((17159193563 : Int)+1) * 9853062243138227588407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2264598394160635412547 rfl
  have hBridge5 : (rdn q11EdgeS001G012082F03AtanRatio) = N3.frac (17159193563) 1099511627776 := root129_rdn_cert (17159193563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17159193563 : Int) * 1099511627776 = (17159193563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082F03AtanRatio) = q11EdgeS001G012082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082F03AtanUp_exact : rup q11EdgeS001G012082F03AtanRatio = q11EdgeS001G012082F03AtanUp := by
  have hBridge1 : q11EdgeS001G012082F03AtanRatio = N3.frac (153768816950000000000) (9853062243138227588407) := rfl
  have hInt2 : 0 < (9853062243138227588407 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17159193564 : Int)-1) * 9853062243138227588407 < (153768816950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7588463848977592175858 rfl
  have hInt4 : (153768816950000000000 : Int) * 1099511627776 ≤ (17159193564 : Int) * 9853062243138227588407 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2264598394160635412548 rfl
  have hBridge5 : (rup q11EdgeS001G012082F03AtanRatio) = N3.frac (17159193564) 1099511627776 := root129_rup_cert (17159193564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F03AtanUp = N3.frac (4289798391) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17159193564 : Int) * 274877906944 = (4289798391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082F03AtanRatio) = q11EdgeS001G012082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082F03AtanH0 : Rat := ((8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G012082F03AtanH1 : Rat := ((2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G012082F03AtanH2 : Rat := ((1224212047087507060475645602081135989012448459826493741381206810324191908013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G012082F03AtanH3 : Rat := ((144661259129624824000840254813059979231934564627279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G012082F03AtanH4 : Rat := ((13295534074447328416053215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F03AtanP1 : Rat := ((294437923732500634969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082F03AtanP2 : Rat := ((86693690931905860649464239003988185630961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082F03AtanP3 : Rat := ((25525910358697479696582961862174855893798323432056174405675209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082F03AtanP4 : Rat := ((7515796047396816453104235917413981855824079537730195554541547031985003789681783521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082F03AtanP5 : Rat := ((2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082F03AtanP6 : Rat := ((651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082F03AtanH6_exact : hsum (-q11EdgeS001G012082F03AtanDown ^ 2) 6 0 = q11EdgeS001G012082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge8 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (-294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082F03AtanH5_exact : hsum (-q11EdgeS001G012082F03AtanDown ^ 2) 5 1 = q11EdgeS001G012082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge8 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (-294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-294437923732500634969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH6)) = q11EdgeS001G012082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F03AtanDown ^ 2) 5 0 q11EdgeS001G012082F03AtanH6 q11EdgeS001G012082F03AtanH5 q11EdgeS001G012082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3961aaff2c87a9c8 : q11EdgeS001G012082F03AtanH4 = N3.frac (13295534074447328416053215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanH4_exact : hsum (-q11EdgeS001G012082F03AtanDown ^ 2) 4 2 = q11EdgeS001G012082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge8 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (-294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F03AtanH4 = N3.frac (13295534074447328416053215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3961aaff2c87a9c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-294437923732500634969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-294437923732500634969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH5) = N3.frac (-294437923732500634969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-294437923732500634969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295534074447328416053215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH5)) = N3.frac (13295534074447328416053215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295534074447328416053215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295534074447328416053215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH5)) = q11EdgeS001G012082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F03AtanDown ^ 2) 4 1 q11EdgeS001G012082F03AtanH5 q11EdgeS001G012082F03AtanH4 q11EdgeS001G012082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_41cf7b93324ca57c : q11EdgeS001G012082F03AtanH3 = N3.frac (144661259129624824000840254813059979231934564627279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanH3_exact : hsum (-q11EdgeS001G012082F03AtanDown ^ 2) 3 3 = q11EdgeS001G012082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge8 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (-294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F03AtanH3 = N3.frac (144661259129624824000840254813059979231934564627279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41cf7b93324ca57c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F03AtanH4 = N3.frac (13295534074447328416053215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3961aaff2c87a9c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-294437923732500634969 : Int) * (13295534074447328416053215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3914709447794985903506232264577102000393875335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH4) = N3.frac (-3914709447794985903506232264577102000393875335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3914709447794985903506232264577102000393875335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144661259129624824000840254813059979231934564627279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH4)) = N3.frac (144661259129624824000840254813059979231934564627279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144661259129624824000840254813059979231934564627279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144661259129624824000840254813059979231934564627279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH4)) = q11EdgeS001G012082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F03AtanDown ^ 2) 3 2 q11EdgeS001G012082F03AtanH4 q11EdgeS001G012082F03AtanH3 q11EdgeS001G012082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13adcd8e3c17fd97 : q11EdgeS001G012082F03AtanH2 = N3.frac (1224212047087507060475645602081135989012448459826493741381206810324191908013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanH2_exact : hsum (-q11EdgeS001G012082F03AtanDown ^ 2) 2 4 = q11EdgeS001G012082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge8 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (-294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F03AtanH2 = N3.frac (1224212047087507060475645602081135989012448459826493741381206810324191908013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13adcd8e3c17fd97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F03AtanH3 = N3.frac (144661259129624824000840254813059979231934564627279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41cf7b93324ca57c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-294437923732500634969 : Int) * (144661259129624824000840254813059979231934564627279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-42593760782655985115913186741308491199576141662039319413257434318719351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH3) = N3.frac (-42593760782655985115913186741308491199576141662039319413257434318719351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-42593760782655985115913186741308491199576141662039319413257434318719351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224212047087507060475645602081135989012448459826493741381206810324191908013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH3)) = N3.frac (1224212047087507060475645602081135989012448459826493741381206810324191908013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224212047087507060475645602081135989012448459826493741381206810324191908013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224212047087507060475645602081135989012448459826493741381206810324191908013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH3)) = q11EdgeS001G012082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F03AtanDown ^ 2) 2 3 q11EdgeS001G012082F03AtanH3 q11EdgeS001G012082F03AtanH2 q11EdgeS001G012082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b16fa71d19745ff4 : q11EdgeS001G012082F03AtanH1 = N3.frac (2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanH1_exact : hsum (-q11EdgeS001G012082F03AtanDown ^ 2) 1 5 = q11EdgeS001G012082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge8 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (-294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F03AtanH1 = N3.frac (2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b16fa71d19745ff4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F03AtanH2 = N3.frac (1224212047087507060475645602081135989012448459826493741381206810324191908013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13adcd8e3c17fd97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-294437923732500634969 : Int) * (1224212047087507060475645602081135989012448459826493741381206810324191908013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-360454453352759879962582732066535244770020565464318061653074437595948481694732494360334139106597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH2) = N3.frac (-360454453352759879962582732066535244770020565464318061653074437595948481694732494360334139106597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-360454453352759879962582732066535244770020565464318061653074437595948481694732494360334139106597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH2)) = N3.frac (2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH2)) = q11EdgeS001G012082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F03AtanDown ^ 2) 1 4 q11EdgeS001G012082F03AtanH2 q11EdgeS001G012082F03AtanH1 q11EdgeS001G012082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d4265f587668993 : q11EdgeS001G012082F03AtanH0 = N3.frac (8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanH0_exact : hsum (-q11EdgeS001G012082F03AtanDown ^ 2) 0 6 = q11EdgeS001G012082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge8 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (-294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F03AtanH0 = N3.frac (8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d4265f587668993
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F03AtanH1 = N3.frac (2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b16fa71d19745ff4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-294437923732500634969 : Int) * (2466704572035298385286287487893766157121353702756469631227179982597067834794945102782160876272638683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-726291372651539804545739716219914143681366653696168901489060105669731407110729325627064249561005525907592690258611905827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH1) = N3.frac (-726291372651539804545739716219914143681366653696168901489060105669731407110729325627064249561005525907592690258611905827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-726291372651539804545739716219914143681366653696168901489060105669731407110729325627064249561005525907592690258611905827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH1)) = N3.frac (8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F03AtanDown ^ 2)) * q11EdgeS001G012082F03AtanH1)) = q11EdgeS001G012082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F03AtanDown ^ 2) 0 5 q11EdgeS001G012082F03AtanH1 q11EdgeS001G012082F03AtanH0 q11EdgeS001G012082F03AtanH1_exact hBridge33
theorem q11EdgeS001G012082F03AtanP0_exact : (q11EdgeS001G012082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0aaef72b56ecc0f : q11EdgeS001G012082F03AtanP1 = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanP1_exact : (q11EdgeS001G012082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G012082F03AtanP1 = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0aaef72b56ecc0f
  have hBridge2 : q11EdgeS001G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge10 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (294437923732500634969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F03AtanP0 * (q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294437923732500634969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (294437923732500634969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F03AtanP0 * (q11EdgeS001G012082F03AtanDown ^ 2)) = q11EdgeS001G012082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03AtanDown ^ 2) 0 q11EdgeS001G012082F03AtanP0 q11EdgeS001G012082F03AtanP1 q11EdgeS001G012082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfb41183d272c58d : q11EdgeS001G012082F03AtanP2 = N3.frac (86693690931905860649464239003988185630961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanP2_exact : (q11EdgeS001G012082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G012082F03AtanP2 = N3.frac (86693690931905860649464239003988185630961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfb41183d272c58d
  have hBridge2 : q11EdgeS001G012082F03AtanP1 = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0aaef72b56ecc0f
  have hBridge3 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge10 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294437923732500634969 : Int) * (294437923732500634969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (86693690931905860649464239003988185630961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F03AtanP1 * (q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (86693690931905860649464239003988185630961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86693690931905860649464239003988185630961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (86693690931905860649464239003988185630961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F03AtanP1 * (q11EdgeS001G012082F03AtanDown ^ 2)) = q11EdgeS001G012082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03AtanDown ^ 2) 1 q11EdgeS001G012082F03AtanP1 q11EdgeS001G012082F03AtanP2 q11EdgeS001G012082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce7d994a08df1b7c : q11EdgeS001G012082F03AtanP3 = N3.frac (25525910358697479696582961862174855893798323432056174405675209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanP3_exact : (q11EdgeS001G012082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G012082F03AtanP3 = N3.frac (25525910358697479696582961862174855893798323432056174405675209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce7d994a08df1b7c
  have hBridge2 : q11EdgeS001G012082F03AtanP2 = N3.frac (86693690931905860649464239003988185630961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfb41183d272c58d
  have hBridge3 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge10 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86693690931905860649464239003988185630961 : Int) * (294437923732500634969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (25525910358697479696582961862174855893798323432056174405675209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F03AtanP2 * (q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (25525910358697479696582961862174855893798323432056174405675209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25525910358697479696582961862174855893798323432056174405675209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (25525910358697479696582961862174855893798323432056174405675209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F03AtanP2 * (q11EdgeS001G012082F03AtanDown ^ 2)) = q11EdgeS001G012082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03AtanDown ^ 2) 2 q11EdgeS001G012082F03AtanP2 q11EdgeS001G012082F03AtanP3 q11EdgeS001G012082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_611f1d04b854de6e : q11EdgeS001G012082F03AtanP4 = N3.frac (7515796047396816453104235917413981855824079537730195554541547031985003789681783521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanP4_exact : (q11EdgeS001G012082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G012082F03AtanP4 = N3.frac (7515796047396816453104235917413981855824079537730195554541547031985003789681783521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_611f1d04b854de6e
  have hBridge2 : q11EdgeS001G012082F03AtanP3 = N3.frac (25525910358697479696582961862174855893798323432056174405675209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce7d994a08df1b7c
  have hBridge3 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge10 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25525910358697479696582961862174855893798323432056174405675209 : Int) * (294437923732500634969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7515796047396816453104235917413981855824079537730195554541547031985003789681783521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F03AtanP3 * (q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (7515796047396816453104235917413981855824079537730195554541547031985003789681783521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7515796047396816453104235917413981855824079537730195554541547031985003789681783521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7515796047396816453104235917413981855824079537730195554541547031985003789681783521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F03AtanP3 * (q11EdgeS001G012082F03AtanDown ^ 2)) = q11EdgeS001G012082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03AtanDown ^ 2) 3 q11EdgeS001G012082F03AtanP3 q11EdgeS001G012082F03AtanP4 q11EdgeS001G012082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_330ef585c68ccdc4 : q11EdgeS001G012082F03AtanP5 = N3.frac (2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanP5_exact : (q11EdgeS001G012082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G012082F03AtanP5 = N3.frac (2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_330ef585c68ccdc4
  have hBridge2 : q11EdgeS001G012082F03AtanP4 = N3.frac (7515796047396816453104235917413981855824079537730195554541547031985003789681783521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_611f1d04b854de6e
  have hBridge3 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge10 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7515796047396816453104235917413981855824079537730195554541547031985003789681783521 : Int) * (294437923732500634969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F03AtanP4 * (q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F03AtanP4 * (q11EdgeS001G012082F03AtanDown ^ 2)) = q11EdgeS001G012082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03AtanDown ^ 2) 4 q11EdgeS001G012082F03AtanP4 q11EdgeS001G012082F03AtanP5 q11EdgeS001G012082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_84e911f507a5bf92 : q11EdgeS001G012082F03AtanP6 = N3.frac (651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanP6_exact : (q11EdgeS001G012082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G012082F03AtanP6 = N3.frac (651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84e911f507a5bf92
  have hBridge2 : q11EdgeS001G012082F03AtanP5 = N3.frac (2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_330ef585c68ccdc4
  have hBridge3 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17159193563 : Int) * (17159193563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294437923732500634969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F03AtanDown ^ 2) = (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanDown) := pow_two q11EdgeS001G012082F03AtanDown
  have hBridge10 : (q11EdgeS001G012082F03AtanDown ^ 2) = N3.frac (294437923732500634969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2212935383392453570279906597433371569437845386305862185610374562010703355601625799286644642584900545849 : Int) * (294437923732500634969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F03AtanP5 * (q11EdgeS001G012082F03AtanDown ^ 2)) = N3.frac (651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F03AtanP5 * (q11EdgeS001G012082F03AtanDown ^ 2)) = q11EdgeS001G012082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F03AtanDown ^ 2) 5 q11EdgeS001G012082F03AtanP5 q11EdgeS001G012082F03AtanP6 q11EdgeS001G012082F03AtanP5_exact hBridge19
def q11EdgeS001G012082F03AtanSeries : QI := ⟨((2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Rat) / (45045 * 2 ^ 520)), ((2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082F03AtanShifted : QI := ⟨((2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Rat) / (45045 * 2 ^ 520)), ((2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082F03AtanPositive : QI := ⟨((4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G012082F03AtanValue : QI := ⟨((854975512735 : Rat) / 549755813888), ((26717984773 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_837070044f9d928c : q11EdgeS001G012082F03AtanSeries.lo = N3.frac (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9005132a7e738c3 : q11EdgeS001G012082F03AtanSeries.hi = N3.frac (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanSeries_exact : atser q11EdgeS001G012082F03AtanRatio = q11EdgeS001G012082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082F03AtanRatio q11EdgeS001G012082F03AtanDown q11EdgeS001G012082F03AtanUp q11EdgeS001G012082F03AtanH0 q11EdgeS001G012082F03AtanP6 q11EdgeS001G012082F03AtanSeries
    q11EdgeS001G012082F03AtanDown_exact q11EdgeS001G012082F03AtanUp_exact q11EdgeS001G012082F03AtanH0_exact q11EdgeS001G012082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F03AtanDown = N3.frac (17159193563) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082F03AtanUp = N3.frac (4289798391) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G012082F03AtanH0 = N3.frac (8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d4265f587668993
  have hBridge7 : q11EdgeS001G012082F03AtanP6 = N3.frac (651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84e911f507a5bf92
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17159193563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17159193563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17159193563 : Int) * (8946769536198486723353214191274216230408749205499563303056745610307674278881244010066094084866116580399496898195311452642013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (153519350235181568873703434726272781908699934225889470829122327500119950935679709058958428825587043343198619143951454594955008812962319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanH0) = N3.frac (153519350235181568873703434726272781908699934225889470829122327500119950935679709058958428825587043343198619143951454594955008812962319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17159193563 : Int) * (651572099640259296587489924735161705474486413422764524503650321497071701299238589117664431187974815816247538953107197193681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11180451777977531937654964982842941216341909125934857826527792366635433260283353535189029357234753902560265361218748776934782679475403 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanP6) = N3.frac (11180451777977531937654964982842941216341909125934857826527792366635433260283353535189029357234753902560265361218748776934782679475403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11180451777977531937654964982842941216341909125934857826527792366635433260283353535189029357234753902560265361218748776934782679475403 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11180451777977531937654964982842941216341909125934857826527792366635433260283353535189029357234753902560265361218748776934782679475403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanP6) / (13 : Rat)) = N3.frac (11180451777977531937654964982842941216341909125934857826527792366635433260283353535189029357234753902560265361218748776934782679475403) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((153519350235181568873703434726272781908699934225889470829122327500119950935679709058958428825587043343198619143951454594955008812962319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11180451777977531937654964982842941216341909125934857826527792366635433260283353535189029357234753902560265361218748776934782679475403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanH0) - ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanP6) / (13 : Rat))) = N3.frac (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((153519350235181568873703434726272781908699934225889470829122327500119950935679709058958428825587043343198619143951454594955008812962319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11180451777977531937654964982842941216341909125934857826527792366635433260283353535189029357234753902560265361218748776934782679475403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2412715582027038499910762004480975835911617426112628120939288944528344475194974718705876575222777578942798948797352085664170506368323516477266558028745181839267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanH0) + ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanP6) / (13 : Rat))) = N3.frac (2412715582027038499910762004480975835911617426112628120939288944528344475194974718705876575222777578942798948797352085664170506368323516477266558028745181839267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4289798391 : Int) * 1099511627776 - (17159193563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G012082F03AtanUp - q11EdgeS001G012082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2412715582027038499910762004480975835911617426112628120939288944528344475194974718705876575222777578942798948797352085664170506368323516477266558028745181839267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanH0) + ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F03AtanUp - q11EdgeS001G012082F03AtanDown)) = N3.frac (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082F03AtanSeries.lo = N3.frac (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_837070044f9d928c
  have hBridge52 : q11EdgeS001G012082F03AtanSeries.hi = N3.frac (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9005132a7e738c3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanH0) - ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanP6) / (13 : Rat))) = q11EdgeS001G012082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanH0) + ((q11EdgeS001G012082F03AtanDown * q11EdgeS001G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F03AtanUp - q11EdgeS001G012082F03AtanDown)) = q11EdgeS001G012082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_45893576fbc26924 : q11EdgeS001G012082F03AtanShifted.lo = N3.frac (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_188c0a48b3d244cb : q11EdgeS001G012082F03AtanShifted.hi = N3.frac (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanShifted_exact : atanS q11EdgeS001G012082F03AtanReduced = q11EdgeS001G012082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082F03AtanReduced q11EdgeS001G012082F03AtanRatio q11EdgeS001G012082F03AtanIndex q11EdgeS001G012082F03AtanSeries q11EdgeS001G012082F03AtanShifted
    q11EdgeS001G012082F03AtanIndex_exact q11EdgeS001G012082F03AtanRatio_exact q11EdgeS001G012082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F03AtanSeries.lo = N3.frac (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_837070044f9d928c
  have hBridge5 : q11EdgeS001G012082F03AtanSeries.hi = N3.frac (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9005132a7e738c3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082F03AtanSeries.lo) = N3.frac (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082F03AtanSeries.hi) = N3.frac (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082F03AtanShifted.lo = N3.frac (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45893576fbc26924
  have hBridge17 : q11EdgeS001G012082F03AtanShifted.hi = N3.frac (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_188c0a48b3d244cb
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082F03AtanSeries.lo) = q11EdgeS001G012082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082F03AtanSeries.hi) = q11EdgeS001G012082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f564bcf5f191ac97 : q11EdgeS001G012082F03AtanPositive.lo = N3.frac (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0257fadcd3943b70 : q11EdgeS001G012082F03AtanPositive.hi = N3.frac (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F03AtanPositive_exact : atanP q11EdgeS001G012082F03AtanMagnitude = q11EdgeS001G012082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082F03AtanMagnitude q11EdgeS001G012082F03AtanReduced q11EdgeS001G012082F03AtanShifted q11EdgeS001G012082F03AtanPositive
    q11EdgeS001G012082F03AtanReduced_exact q11EdgeS001G012082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F03AtanMagnitude = N3.frac (9853062243138227588407) (153768816950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt7 : (1 : Int) * 153768816950000000000 < (9853062243138227588407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9699293426188227588406 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082F03AtanShifted.lo = N3.frac (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45893576fbc26924
  have hBridge24 : q11EdgeS001G012082F03AtanShifted.hi = N3.frac (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_188c0a48b3d244cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2412715582167657663359745874543559883127650602355073724275632570018795200441299588681012917581096767355293944638246489776534267696648970541740098840367022817187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F03AtanShifted.hi) = N3.frac (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2412715582027038499910684523950154451615289477205297019356659695098101746630236881104775791670283815302800088823906448819625763729370270548242399984776417296477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F03AtanShifted.lo) = N3.frac (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082F03AtanPositive.lo = N3.frac (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f564bcf5f191ac97
  have hBridge46 : q11EdgeS001G012082F03AtanPositive.hi = N3.frac (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0257fadcd3943b70
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F03AtanShifted.hi) = q11EdgeS001G012082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F03AtanShifted.lo) = q11EdgeS001G012082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082F03AtanValue_exact : atanI q11EdgeS001G012082F03AtanArgument = q11EdgeS001G012082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082F03AtanArgument q11EdgeS001G012082F03AtanMagnitude q11EdgeS001G012082F03AtanPositive q11EdgeS001G012082F03AtanValue
    q11EdgeS001G012082F03AtanMagnitude_exact q11EdgeS001G012082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F03AtanArgument = N3.frac (9853062243138227588407) (153768816950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt7 : (0 : Int) * 153768816950000000000 ≤ (9853062243138227588407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9853062243138227588407 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F03AtanPositive.lo = N3.frac (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f564bcf5f191ac97
  have hBridge10 : q11EdgeS001G012082F03AtanPositive.hi = N3.frac (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0257fadcd3943b70
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709951025470 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2742487237395166625288522024482096912502699257609018665933200948695937182666505805858383394009171653631730713730089906916154978957300076192313612957676877760112748749737951232 rfl
  have hInt13 : (4586255698021970417500946228881498730480284096158213891970858761591183983807038833850406703654717903659241532332172423810319344150588826106915518745844162252136257780657718057 : Int) * 1099511627776 < ((1709951025470 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206510361258467585406360573389887163729273561671178402912296244821869754514465500635954632167235401545503100000428961056048847464888074409430057547591960639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G012082F03AtanPositive.lo) = N3.frac (1709951025470) 1099511627776 := root129_rdn_cert (1709951025470 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709951025472 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2742487253609077259806115786776280985868975827694000158457311714687790820138760815852951097542375561986026448553651861622771652688742094652144696301399303865878453218101428223 rfl
  have hInt17 : (4586255698024652515207209263265174567387494645110055820426187267253302541436175810547828142017815695220790635179239838895716860111927858053464039763475858878266428464727030999 : Int) * 1099511627776 ≤ (1709951025472 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206510345044556950888766811095703090362996991586196910388185478830016117042210490641386928634031493191207365176867006349432173733446055949598974203869534534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G012082F03AtanPositive.hi) = N3.frac (1709951025472) 1099511627776 := root129_rup_cert (1709951025472 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082F03AtanValue.lo = N3.frac (854975512735) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G012082F03AtanValue.hi = N3.frac (26717984773) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709951025470 : Int) * 549755813888 = (854975512735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082F03AtanPositive.lo) = q11EdgeS001G012082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709951025472 : Int) * 17179869184 = (26717984773 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082F03AtanPositive.hi) = q11EdgeS001G012082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082F03 : EV := ⟨⟨((2594954800347 : Rat) / 549755813888), ((5189909600701 : Rat) / 1099511627776)⟩, ⟨((244016891993 : Rat) / 137438953472), ((1952135135945 : Rat) / 1099511627776)⟩, ⟨((854975512735 : Rat) / 549755813888), ((26717984773 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS001G012082F03AtU_exact : edge q11EdgeS001G012082F03U q11EdgeS001G012082Y = q11EdgeS001G012082F03 := by
  refine q11Edge082_exact q11EdgeS001G012082F03U q11EdgeS001G012082Y q11EdgeS001G012082F03LogArgument q11EdgeS001G012082F03AtanArgument q11EdgeS001G012082F03LogValue q11EdgeS001G012082F03AtanValue q11EdgeS001G012082F03
    q11EdgeS001G012082F03LogArgument_exact q11EdgeS001G012082F03AtanArgument_exact q11EdgeS001G012082F03LogValue_exact q11EdgeS001G012082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F03U = N3.frac (29559186729414682765221) (5008115926149227645000) := rfl
  have hBridge5 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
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
  have hInt17 : 0 < (5008115926149227645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5008115926149227644999 rfl
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (29559186729414682765221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29559186729414682765221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082F03LogValue.lo = N3.frac (244016891993) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G012082F03LogValue.hi = N3.frac (1952135135945) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (244016891993 : Int) * (137438953472 : Int) = (244016891993 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.lo) = N3.frac (244016891993) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952135135945 : Int) * (1099511627776 : Int) = (1952135135945 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.hi) = N3.frac (1952135135945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082F03AtanValue.lo = N3.frac (854975512735) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G012082F03AtanValue.hi = N3.frac (26717984773) (17179869184) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((244016891993 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (106577938521 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.lo) - (1 : Rat)) = N3.frac (106577938521) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688310211756405886429891133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29559186729414682765221 : Int) * (106577938521 : Int) * (688310211756405886429891133440000 : Int) = (3150357185978317122066442014978141 : Int) * 5008115926149227645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.lo) - (1 : Rat))) = N3.frac (3150357185978317122066442014978141) (688310211756405886429891133440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (854975512735 : Int) * (4301938823477536790186819584 : Int) = (616258936474127854023046875 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082F03AtanValue.lo) = N3.frac (616258936474127854023046875) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688310211756405886429891133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688310211756405886429891133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3150357185978317122066442014978141 : Int) * 4301938823477536790186819584 + (616258936474127854023046875 : Int) * 688310211756405886429891133440000) * (688310211756405886429891133440000 : Int) = (3248958615814177578710129514978141 : Int) * 688310211756405886429891133440000 * 4301938823477536790186819584 := rfl
  have hBridge57 : ((q11EdgeS001G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F03AtanValue.lo)) = N3.frac (3248958615814177578710129514978141) (688310211756405886429891133440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952135135945 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852623508169 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.hi) - (1 : Rat)) = N3.frac (852623508169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29559186729414682765221 : Int) * (852623508169 : Int) * (5506481694051247091439129067520000 : Int) = (25202857487856096163260950802590349 : Int) * 5008115926149227645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.hi) - (1 : Rat))) = N3.frac (25202857487856096163260950802590349) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134435588233673024693338112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (26717984773 : Int) * (134435588233673024693338112 : Int) = (19258091764839020167265625 : Int) * 1001623185229845529 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082F03AtanValue.hi) = N3.frac (19258091764839020167265625) (134435588233673024693338112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134435588233673024693338112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25202857487856096163260950802590349 : Int) * 134435588233673024693338112 + (19258091764839020167265625 : Int) * 5506481694051247091439129067520000) * (5506481694051247091439129067520000 : Int) = (25991668926543902429312150802590349 : Int) * 5506481694051247091439129067520000 * 134435588233673024693338112 := rfl
  have hBridge77 : ((q11EdgeS001G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F03AtanValue.hi)) = N3.frac (25991668926543902429312150802590349) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688310211756405886429891133440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5189909600694 : Int) * 688310211756405886429891133440000 ≤ (3248958615814177578710129514978141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415146668349459895915713361084416 rfl
  have hInt80 : (3248958615814177578710129514978141 : Int) * 1099511627776 < ((5189909600694 : Int)+1) * 688310211756405886429891133440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273163543406945990514177772355583 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F03AtanValue.lo))) = N3.frac (5189909600694) 1099511627776 := root129_rdn_cert (5189909600694 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506481694051247091439129067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5189909600701 : Int)-1) * 5506481694051247091439129067520000 < (25991668926543902429312150802590349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3797376312436977803212927033933823 rfl
  have hInt84 : (25991668926543902429312150802590349 : Int) * 1099511627776 ≤ (5189909600701 : Int) * 5506481694051247091439129067520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1709105381614269288226202033586176 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F03AtanValue.hi))) = N3.frac (5189909600701) 1099511627776 := root129_rup_cert (5189909600701 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082F03.g.lo = N3.frac (2594954800347) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5189909600694 : Int) * 549755813888 = (2594954800347 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F03AtanValue.lo))) = q11EdgeS001G012082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082F03.g.hi = N3.frac (5189909600701) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5189909600701 : Int) * 1099511627776 = (5189909600701 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F03AtanValue.hi))) = q11EdgeS001G012082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082F03.l.lo = N3.frac (244016891993) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (244016891993 : Int) * 137438953472 = (244016891993 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.lo) = q11EdgeS001G012082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082F03.l.hi = N3.frac (1952135135945) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952135135945 : Int) * 1099511627776 = (1952135135945 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F03LogValue.hi) = q11EdgeS001G012082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082F03.a.lo = N3.frac (854975512735) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854975512735 : Int) * 549755813888 = (854975512735 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G012082F03AtanValue.lo = q11EdgeS001G012082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082F03.a.hi = N3.frac (26717984773) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26717984773 : Int) * 17179869184 = (26717984773 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS001G012082F03AtanValue.hi = q11EdgeS001G012082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082F03_exact : edge (q11EdgeS001G012082X + frequencyEdge 3) q11EdgeS001G012082Y = q11EdgeS001G012082F03 := by
  rw [q11EdgeS001G012082F03U_exact]
  exact q11EdgeS001G012082F03AtU_exact

end Li2Lean.P0.Q11Data
end
