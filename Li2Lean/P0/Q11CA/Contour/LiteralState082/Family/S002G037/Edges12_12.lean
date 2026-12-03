/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082F03U : Rat := ((29668773024838546361949 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082F03LogArgument : Rat := ((881306681221913838740337322528689903315078601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082F03AtanArgument : Rat := ((29668773024838546361949 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082F03U_exact : q11EdgeS002G037082X + frequencyEdge 3 = q11EdgeS002G037082F03U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 2 + (7 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (29668773024838546361949 : Int) * 5040830206232774005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G037082X + frequencyEdge 3) = N3.frac (29668773024838546361949) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082F03U = N3.frac (29668773024838546361949) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29668773024838546361949 : Int) * 5040830206232774005000 = (29668773024838546361949 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X + frequencyEdge 3) = q11EdgeS002G037082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082F03LogArgument_exact : q11EdgeS002G037082F03U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082F03LogArgument := by
  have hBridge1 : q11EdgeS002G037082F03U = N3.frac (29668773024838546361949) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29668773024838546361949 : Int) * (29668773024838546361949 : Int) * (25409969168068750907205373797403740025000000 : Int) = (880236092799387387942234822528689903315078601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082F03U * q11EdgeS002G037082F03U) = N3.frac (880236092799387387942234822528689903315078601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03U ^ 2) = (q11EdgeS002G037082F03U * q11EdgeS002G037082F03U) := pow_two q11EdgeS002G037082F03U
  have hBridge8 : (q11EdgeS002G037082F03U ^ 2) = N3.frac (880236092799387387942234822528689903315078601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((880236092799387387942234822528689903315078601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (881306681221913838740337322528689903315078601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082F03U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (881306681221913838740337322528689903315078601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082F03LogArgument = N3.frac (881306681221913838740337322528689903315078601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (881306681221913838740337322528689903315078601 : Int) * 25409969168068750907205373797403740025000000 = (881306681221913838740337322528689903315078601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082F03U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082F03AtanArgument_exact : q11EdgeS002G037082F03U / q11EdgeS002G037082Y = q11EdgeS002G037082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G037082F03U = N3.frac (29668773024838546361949) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29668773024838546361949 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (29668773024838546361949 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082F03U / q11EdgeS002G037082Y) = N3.frac (29668773024838546361949) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082F03AtanArgument = N3.frac (29668773024838546361949) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29668773024838546361949 : Int) * 1034692428950000000000 = (29668773024838546361949 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082F03U / q11EdgeS002G037082Y) = q11EdgeS002G037082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082F03LogK : Int := 5
def q11EdgeS002G037082F03LogDown : Rat := ((1191716006755 : Rat) / 1099511627776)
def q11EdgeS002G037082F03LogUp : Rat := ((297929001689 : Rat) / 274877906944)
def q11EdgeS002G037082F03LogY : Rat := ((92204378979 : Rat) / 2291227634531)
theorem q11EdgeS002G037082F03LogK_exact : logRed q11EdgeS002G037082F03LogArgument = q11EdgeS002G037082F03LogK := by
  have hBridge1 : q11EdgeS002G037082F03LogArgument = N3.frac (881306681221913838740337322528689903315078601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7408528744296273108095558500103411868118599 : Int) * 881306681221913838740337322528689903315078601 + (256953711245653699797997387731650011330276867 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082F03LogArgument.num = (881306681221913838740337322528689903315078601 : Int) ∧ q11EdgeS002G037082F03LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (-7408528744296273108095558500103411868118599) (256953711245653699797997387731650011330276867) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 881306681221913838740337322528689903315078601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (881306681221913838740337322528689903315078601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 881306681221913838740337322528689903315078601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (813119013378200029030571961516919680800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (881306681221913838740337322528689903315078601 : Int) * 1 * (813119013378200029030571961516919680800000000 : Int) = (881306681221913838740337322528689903315078601 : Int) * 25409969168068750907205373797403740025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082F03LogArgument / pow2z (5 : Int)) = N3.frac (881306681221913838740337322528689903315078601) (813119013378200029030571961516919680800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (813119013378200029030571961516919680800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813119013378200029030571961516919680799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (881306681221913838740337322528689903315078601 : Int) * 3 ≤ (4 : Int) * 813119013378200029030571961516919680800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608556009847058599901275878481609013254764197 rfl
  have hBridge42 : (q11EdgeS002G037082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (813119013378200029030571961516919680800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813119013378200029030571961516919680799999999 rfl
  have hInt45 : (2 : Int) * 813119013378200029030571961516919680800000000 ≤ (881306681221913838740337322528689903315078601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017682016909341458159868044552230348345235803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G037082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 881306681221913838740337322528689903315078601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G037082F03LogDown_exact : rdn (q11EdgeS002G037082F03LogArgument / pow2z q11EdgeS002G037082F03LogK) = q11EdgeS002G037082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogArgument = N3.frac (881306681221913838740337322528689903315078601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813119013378200029030571961516919680800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881306681221913838740337322528689903315078601 : Int) * 1 * (813119013378200029030571961516919680800000000 : Int) = (881306681221913838740337322528689903315078601 : Int) * 25409969168068750907205373797403740025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F03LogArgument / pow2z q11EdgeS002G037082F03LogK) = N3.frac (881306681221913838740337322528689903315078601) (813119013378200029030571961516919680800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813119013378200029030571961516919680800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1191716006755 : Int) * 813119013378200029030571961516919680800000000 ≤ (881306681221913838740337322528689903315078601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536856349470767092234297683652887386894821376 rfl
  have hInt18 : (881306681221913838740337322528689903315078601 : Int) * 1099511627776 < ((1191716006755 : Int)+1) * 813119013378200029030571961516919680800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276262663907432936796274277864032293905178623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082F03LogArgument / pow2z q11EdgeS002G037082F03LogK)) = N3.frac (1191716006755) 1099511627776 := root129_rdn_cert (1191716006755 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F03LogDown = N3.frac (1191716006755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191716006755 : Int) * 1099511627776 = (1191716006755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082F03LogArgument / pow2z q11EdgeS002G037082F03LogK)) = q11EdgeS002G037082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F03LogUp_exact : rup (q11EdgeS002G037082F03LogArgument / pow2z q11EdgeS002G037082F03LogK) = q11EdgeS002G037082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogArgument = N3.frac (881306681221913838740337322528689903315078601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813119013378200029030571961516919680800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881306681221913838740337322528689903315078601 : Int) * 1 * (813119013378200029030571961516919680800000000 : Int) = (881306681221913838740337322528689903315078601 : Int) * 25409969168068750907205373797403740025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F03LogArgument / pow2z q11EdgeS002G037082F03LogK) = N3.frac (881306681221913838740337322528689903315078601) (813119013378200029030571961516919680800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813119013378200029030571961516919680800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1191716006756 : Int)-1) * 813119013378200029030571961516919680800000000 < (881306681221913838740337322528689903315078601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536856349470767092234297683652887386894821375 rfl
  have hInt18 : (881306681221913838740337322528689903315078601 : Int) * 1099511627776 ≤ (1191716006756 : Int) * 813119013378200029030571961516919680800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276262663907432936796274277864032293905178624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082F03LogArgument / pow2z q11EdgeS002G037082F03LogK)) = N3.frac (1191716006756) 1099511627776 := root129_rup_cert (1191716006756 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F03LogUp = N3.frac (297929001689) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191716006756 : Int) * 274877906944 = (297929001689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082F03LogArgument / pow2z q11EdgeS002G037082F03LogK)) = q11EdgeS002G037082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F03LogY_exact : logCoordinate q11EdgeS002G037082F03LogDown = q11EdgeS002G037082F03LogY := by
  have hBridge1 : q11EdgeS002G037082F03LogDown = N3.frac (1191716006755) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1191716006755 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (92204378979 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082F03LogDown - (1 : Rat)) = N3.frac (92204378979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1191716006755 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2291227634531 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082F03LogDown + (1 : Rat)) = N3.frac (2291227634531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92204378979 : Int) * 1099511627776 * (2291227634531 : Int) = (92204378979 : Int) * 1099511627776 * (2291227634531 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082F03LogDown - (1 : Rat)) / (q11EdgeS002G037082F03LogDown + (1 : Rat))) = N3.frac (92204378979) (2291227634531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082F03LogDown = ((q11EdgeS002G037082F03LogDown - (1 : Rat)) / (q11EdgeS002G037082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082F03LogDown = N3.frac (92204378979) (2291227634531) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt23 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92204378979 : Int) * 2291227634531 = (92204378979 : Int) * 2291227634531 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082F03LogDown = q11EdgeS002G037082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082F03LogH0 : Rat := ((1535952269587254947733287618238018129507234125771135903608594097205198879347575925941003508245706545643327645919691714746980332 : Rat) / 1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385)
def q11EdgeS002G037082F03LogH1 : Rat := ((292704171895955656308285263993156395196543960329002205432883531576568391325425962563184253461254702401 : Rat) / 877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355)
def q11EdgeS002G037082F03LogH2 : Rat := ((11153286773556122269351055413391481546751386227663394450720251955077344599392 : Rat) / 55701919544434472653822397986294292376707060688495328898771514795925727612185)
def q11EdgeS002G037082F03LogH3 : Rat := ((303537982839721315949932708797616635359503318654951 : Rat) / 2122089419075784280244835802993423767493031938577117)
def q11EdgeS002G037082F03LogH4 : Rat := ((57823479633149866253231540 : Rat) / 519722683250613648655406139)
def q11EdgeS002G037082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F03LogP1 : Rat := ((8501647502903057082441 : Rat) / 5249724073238521703589961)
def q11EdgeS002G037082F03LogP2 : Rat := ((72278010263617785983011383518910851070518481 : Rat) / 27559602845140055587595270168745763214195219981521)
def q11EdgeS002G037082F03LogP3 : Rat := ((614482165472487680758542674230486611956246014956203143001031092121 : Rat) / 144680310505024604295642592172192967212226131658429425711094843625781110681)
def q11EdgeS002G037082F03LogP4 : Rat := ((5224110767667638012410250302772140437959839420918777523912446428468256978847518162547361 : Rat) / 759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441)
def q11EdgeS002G037082F03LogP5 : Rat := ((44413548262830547302646399463618420218358400827495980034847765619672718613732324377419078404825999021143988201 : Rat) / 3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801)
def q11EdgeS002G037082F03LogP6 : Rat := ((377588331683757731239920897880664781868481670823092195176066339392697658990075750144538480017536594008596427441646535756961988278641 : Rat) / 20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761)
theorem q11EdgeS002G037082F03LogH6_exact : hsum (q11EdgeS002G037082F03LogY ^ 2) 6 0 = q11EdgeS002G037082F03LogH6 := by
  have hBridge1 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt2 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge6 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge8 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082F03LogH5_exact : hsum (q11EdgeS002G037082F03LogY ^ 2) 5 1 = q11EdgeS002G037082F03LogH5 := by
  have hBridge1 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt2 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge6 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge8 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8501647502903057082441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5249724073238521703589961 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH6)) = q11EdgeS002G037082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 5 0 q11EdgeS002G037082F03LogH6 q11EdgeS002G037082F03LogH5 q11EdgeS002G037082F03LogH6_exact hBridge32
theorem q11EdgeS002G037082F03LogH4_exact : hsum (q11EdgeS002G037082F03LogY ^ 2) 4 2 = q11EdgeS002G037082F03LogH4 := by
  have hBridge1 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt2 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge6 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge8 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogH4 = N3.frac (57823479633149866253231540) (519722683250613648655406139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57746964805623738739489571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8501647502903057082441 : Int) * (1 : Int) * (57746964805623738739489571 : Int) = (8501647502903057082441 : Int) * 5249724073238521703589961 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH5) = N3.frac (8501647502903057082441) (57746964805623738739489571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57746964805623738739489571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519722683250613648655406139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57746964805623738739489571 + (8501647502903057082441 : Int) * 9) * (519722683250613648655406139 : Int) = (57823479633149866253231540 : Int) * 9 * 57746964805623738739489571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH5)) = N3.frac (57823479633149866253231540) (519722683250613648655406139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519722683250613648655406139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519722683250613648655406139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57823479633149866253231540 : Int) * 519722683250613648655406139 = (57823479633149866253231540 : Int) * 519722683250613648655406139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH5)) = q11EdgeS002G037082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 4 1 q11EdgeS002G037082F03LogH5 q11EdgeS002G037082F03LogH4 q11EdgeS002G037082F03LogH5_exact hBridge32
theorem q11EdgeS002G037082F03LogH3_exact : hsum (q11EdgeS002G037082F03LogY ^ 2) 3 3 = q11EdgeS002G037082F03LogH3 := by
  have hBridge1 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt2 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge6 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge8 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogH3 = N3.frac (303537982839721315949932708797616635359503318654951) (2122089419075784280244835802993423767493031938577117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F03LogH4 = N3.frac (57823479633149866253231540) (519722683250613648655406139) := rfl
  have hInt19 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519722683250613648655406139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303155631296540611463547971856203395356147419796731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8501647502903057082441 : Int) * (57823479633149866253231540 : Int) * (303155631296540611463547971856203395356147419796731 : Int) = (54621649025814926626390991630462857622271265460 : Int) * 5249724073238521703589961 * 519722683250613648655406139 := rfl
  have hBridge23 : ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH4) = N3.frac (54621649025814926626390991630462857622271265460) (303155631296540611463547971856203395356147419796731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303155631296540611463547971856203395356147419796731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2122089419075784280244835802993423767493031938577117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303155631296540611463547971856203395356147419796731 + (54621649025814926626390991630462857622271265460 : Int) * 7) * (2122089419075784280244835802993423767493031938577117 : Int) = (303537982839721315949932708797616635359503318654951 : Int) * 7 * 303155631296540611463547971856203395356147419796731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH4)) = N3.frac (303537982839721315949932708797616635359503318654951) (2122089419075784280244835802993423767493031938577117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2122089419075784280244835802993423767493031938577117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2122089419075784280244835802993423767493031938577117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303537982839721315949932708797616635359503318654951 : Int) * 2122089419075784280244835802993423767493031938577117 = (303537982839721315949932708797616635359503318654951 : Int) * 2122089419075784280244835802993423767493031938577117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH4)) = q11EdgeS002G037082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 3 2 q11EdgeS002G037082F03LogH4 q11EdgeS002G037082F03LogH3 q11EdgeS002G037082F03LogH4_exact hBridge32
theorem q11EdgeS002G037082F03LogH2_exact : hsum (q11EdgeS002G037082F03LogY ^ 2) 2 4 = q11EdgeS002G037082F03LogH2 := by
  have hBridge1 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt2 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge6 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge8 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogH2 = N3.frac (11153286773556122269351055413391481546751386227663394450720251955077344599392) (55701919544434472653822397986294292376707060688495328898771514795925727612185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F03LogH3 = N3.frac (303537982839721315949932708797616635359503318654951) (2122089419075784280244835802993423767493031938577117) := rfl
  have hInt19 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2122089419075784280244835802993423767493031938577117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11140383908886894530764479597258858475341412137699065779754302959185145522437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8501647502903057082441 : Int) * (303537982839721315949932708797616635359503318654951 : Int) * (11140383908886894530764479597258858475341412137699065779754302959185145522437 : Int) = (2580572933845547717315163226524614281994817992865734193189799178439815391 : Int) * 5249724073238521703589961 * 2122089419075784280244835802993423767493031938577117 := rfl
  have hBridge23 : ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH3) = N3.frac (2580572933845547717315163226524614281994817992865734193189799178439815391) (11140383908886894530764479597258858475341412137699065779754302959185145522437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11140383908886894530764479597258858475341412137699065779754302959185145522437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55701919544434472653822397986294292376707060688495328898771514795925727612185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11140383908886894530764479597258858475341412137699065779754302959185145522437 + (2580572933845547717315163226524614281994817992865734193189799178439815391 : Int) * 5) * (55701919544434472653822397986294292376707060688495328898771514795925727612185 : Int) = (11153286773556122269351055413391481546751386227663394450720251955077344599392 : Int) * 5 * 11140383908886894530764479597258858475341412137699065779754302959185145522437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH3)) = N3.frac (11153286773556122269351055413391481546751386227663394450720251955077344599392) (55701919544434472653822397986294292376707060688495328898771514795925727612185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55701919544434472653822397986294292376707060688495328898771514795925727612185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55701919544434472653822397986294292376707060688495328898771514795925727612185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11153286773556122269351055413391481546751386227663394450720251955077344599392 : Int) * 55701919544434472653822397986294292376707060688495328898771514795925727612185 = (11153286773556122269351055413391481546751386227663394450720251955077344599392 : Int) * 55701919544434472653822397986294292376707060688495328898771514795925727612185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH3)) = q11EdgeS002G037082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 2 3 q11EdgeS002G037082F03LogH3 q11EdgeS002G037082F03LogH2 q11EdgeS002G037082F03LogH3_exact hBridge32
theorem q11EdgeS002G037082F03LogH1_exact : hsum (q11EdgeS002G037082F03LogY ^ 2) 1 5 = q11EdgeS002G037082F03LogH1 := by
  have hBridge1 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt2 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge6 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge8 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogH1 = N3.frac (292704171895955656308285263993156395196543960329002205432883531576568391325425962563184253461254702401) (877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F03LogH2 = N3.frac (11153286773556122269351055413391481546751386227663394450720251955077344599392) (55701919544434472653822397986294292376707060688495328898771514795925727612185) := rfl
  have hInt19 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55701919544434472653822397986294292376707060688495328898771514795925727612185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292419707958012961004801092920886624501055841980730134940332133938172463615190446281596627938867274785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8501647502903057082441 : Int) * (11153286773556122269351055413391481546751386227663394450720251955077344599392 : Int) * (292419707958012961004801092920886624501055841980730134940332133938172463615190446281596627938867274785 : Int) = (94821312647565101161390357423256898496039449424023497517132546131975903411838760529208507462475872 : Int) * 5249724073238521703589961 * 55701919544434472653822397986294292376707060688495328898771514795925727612185 := rfl
  have hBridge23 : ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH2) = N3.frac (94821312647565101161390357423256898496039449424023497517132546131975903411838760529208507462475872) (292419707958012961004801092920886624501055841980730134940332133938172463615190446281596627938867274785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292419707958012961004801092920886624501055841980730134940332133938172463615190446281596627938867274785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 292419707958012961004801092920886624501055841980730134940332133938172463615190446281596627938867274785 + (94821312647565101161390357423256898496039449424023497517132546131975903411838760529208507462475872 : Int) * 3) * (877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355 : Int) = (292704171895955656308285263993156395196543960329002205432883531576568391325425962563184253461254702401 : Int) * 3 * 292419707958012961004801092920886624501055841980730134940332133938172463615190446281596627938867274785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH2)) = N3.frac (292704171895955656308285263993156395196543960329002205432883531576568391325425962563184253461254702401) (877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (292704171895955656308285263993156395196543960329002205432883531576568391325425962563184253461254702401 : Int) * 877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355 = (292704171895955656308285263993156395196543960329002205432883531576568391325425962563184253461254702401 : Int) * 877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH2)) = q11EdgeS002G037082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 1 4 q11EdgeS002G037082F03LogH2 q11EdgeS002G037082F03LogH1 q11EdgeS002G037082F03LogH2_exact hBridge32
theorem q11EdgeS002G037082F03LogH0_exact : hsum (q11EdgeS002G037082F03LogY ^ 2) 0 6 = q11EdgeS002G037082F03LogH0 := by
  have hBridge1 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt2 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge6 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge8 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F03LogH0 = N3.frac (1535952269587254947733287618238018129507234125771135903608594097205198879347575925941003508245706545643327645919691714746980332) (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F03LogH1 = N3.frac (292704171895955656308285263993156395196543960329002205432883531576568391325425962563184253461254702401) (877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355) := rfl
  have hInt19 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8501647502903057082441 : Int) * (292704171895955656308285263993156395196543960329002205432883531576568391325425962563184253461254702401 : Int) * (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 : Int) = (829489230696186194948924872974700013225078681000353491184024494333248369103752817393426956112824718834216126562479592546947 : Int) * 5249724073238521703589961 * 877259123874038883014403278762659873503167525942190404820996401814517390845571338844789883816601824355 := rfl
  have hBridge23 : ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH1) = N3.frac (829489230696186194948924872974700013225078681000353491184024494333248369103752817393426956112824718834216126562479592546947) (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 + (829489230696186194948924872974700013225078681000353491184024494333248369103752817393426956112824718834216126562479592546947 : Int) * 1) * (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 : Int) = (1535952269587254947733287618238018129507234125771135903608594097205198879347575925941003508245706545643327645919691714746980332 : Int) * 1 * 1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH1)) = N3.frac (1535952269587254947733287618238018129507234125771135903608594097205198879347575925941003508245706545643327645919691714746980332) (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1535952269587254947733287618238018129507234125771135903608594097205198879347575925941003508245706545643327645919691714746980332 : Int) * 1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 = (1535952269587254947733287618238018129507234125771135903608594097205198879347575925941003508245706545643327645919691714746980332 : Int) * 1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F03LogY ^ 2) * q11EdgeS002G037082F03LogH1)) = q11EdgeS002G037082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 0 5 q11EdgeS002G037082F03LogH1 q11EdgeS002G037082F03LogH0 q11EdgeS002G037082F03LogH1_exact hBridge32
theorem q11EdgeS002G037082F03LogP0_exact : (q11EdgeS002G037082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F03LogP0 := by
  have hBridge1 : q11EdgeS002G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082F03LogP1_exact : (q11EdgeS002G037082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F03LogP1 := by
  have hBridge1 : q11EdgeS002G037082F03LogP1 = N3.frac (8501647502903057082441) (5249724073238521703589961) := rfl
  have hBridge2 : q11EdgeS002G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt4 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge8 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge10 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8501647502903057082441 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 1 * 5249724073238521703589961 := rfl
  have hBridge15 : (q11EdgeS002G037082F03LogP0 * (q11EdgeS002G037082F03LogY ^ 2)) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8501647502903057082441 : Int) * 5249724073238521703589961 = (8501647502903057082441 : Int) * 5249724073238521703589961 := rfl
  have hBridge19 : (q11EdgeS002G037082F03LogP0 * (q11EdgeS002G037082F03LogY ^ 2)) = q11EdgeS002G037082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 0 q11EdgeS002G037082F03LogP0 q11EdgeS002G037082F03LogP1 q11EdgeS002G037082F03LogP0_exact hBridge19
theorem q11EdgeS002G037082F03LogP2_exact : (q11EdgeS002G037082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F03LogP2 := by
  have hBridge1 : q11EdgeS002G037082F03LogP2 = N3.frac (72278010263617785983011383518910851070518481) (27559602845140055587595270168745763214195219981521) := rfl
  have hBridge2 : q11EdgeS002G037082F03LogP1 = N3.frac (8501647502903057082441) (5249724073238521703589961) := rfl
  have hBridge3 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt4 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge8 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge10 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge9.trans hBridge8
  have hInt11 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27559602845140055587595270168745763214195219981521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8501647502903057082441 : Int) * (8501647502903057082441 : Int) * (27559602845140055587595270168745763214195219981521 : Int) = (72278010263617785983011383518910851070518481 : Int) * 5249724073238521703589961 * 5249724073238521703589961 := rfl
  have hBridge15 : (q11EdgeS002G037082F03LogP1 * (q11EdgeS002G037082F03LogY ^ 2)) = N3.frac (72278010263617785983011383518910851070518481) (27559602845140055587595270168745763214195219981521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27559602845140055587595270168745763214195219981521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27559602845140055587595270168745763214195219981521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72278010263617785983011383518910851070518481 : Int) * 27559602845140055587595270168745763214195219981521 = (72278010263617785983011383518910851070518481 : Int) * 27559602845140055587595270168745763214195219981521 := rfl
  have hBridge19 : (q11EdgeS002G037082F03LogP1 * (q11EdgeS002G037082F03LogY ^ 2)) = q11EdgeS002G037082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 1 q11EdgeS002G037082F03LogP1 q11EdgeS002G037082F03LogP2 q11EdgeS002G037082F03LogP1_exact hBridge19
theorem q11EdgeS002G037082F03LogP3_exact : (q11EdgeS002G037082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F03LogP3 := by
  have hBridge1 : q11EdgeS002G037082F03LogP3 = N3.frac (614482165472487680758542674230486611956246014956203143001031092121) (144680310505024604295642592172192967212226131658429425711094843625781110681) := rfl
  have hBridge2 : q11EdgeS002G037082F03LogP2 = N3.frac (72278010263617785983011383518910851070518481) (27559602845140055587595270168745763214195219981521) := rfl
  have hBridge3 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt4 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge8 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge10 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge9.trans hBridge8
  have hInt11 : (27559602845140055587595270168745763214195219981521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144680310505024604295642592172192967212226131658429425711094843625781110681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72278010263617785983011383518910851070518481 : Int) * (8501647502903057082441 : Int) * (144680310505024604295642592172192967212226131658429425711094843625781110681 : Int) = (614482165472487680758542674230486611956246014956203143001031092121 : Int) * 27559602845140055587595270168745763214195219981521 * 5249724073238521703589961 := rfl
  have hBridge15 : (q11EdgeS002G037082F03LogP2 * (q11EdgeS002G037082F03LogY ^ 2)) = N3.frac (614482165472487680758542674230486611956246014956203143001031092121) (144680310505024604295642592172192967212226131658429425711094843625781110681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144680310505024604295642592172192967212226131658429425711094843625781110681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144680310505024604295642592172192967212226131658429425711094843625781110681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (614482165472487680758542674230486611956246014956203143001031092121 : Int) * 144680310505024604295642592172192967212226131658429425711094843625781110681 = (614482165472487680758542674230486611956246014956203143001031092121 : Int) * 144680310505024604295642592172192967212226131658429425711094843625781110681 := rfl
  have hBridge19 : (q11EdgeS002G037082F03LogP2 * (q11EdgeS002G037082F03LogY ^ 2)) = q11EdgeS002G037082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 2 q11EdgeS002G037082F03LogP2 q11EdgeS002G037082F03LogP3 q11EdgeS002G037082F03LogP2_exact hBridge19
theorem q11EdgeS002G037082F03LogP4_exact : (q11EdgeS002G037082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F03LogP4 := by
  have hBridge1 : q11EdgeS002G037082F03LogP4 = N3.frac (5224110767667638012410250302772140437959839420918777523912446428468256978847518162547361) (759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441) := rfl
  have hBridge2 : q11EdgeS002G037082F03LogP3 = N3.frac (614482165472487680758542674230486611956246014956203143001031092121) (144680310505024604295642592172192967212226131658429425711094843625781110681) := rfl
  have hBridge3 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt4 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge8 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge10 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge9.trans hBridge8
  have hInt11 : (144680310505024604295642592172192967212226131658429425711094843625781110681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (614482165472487680758542674230486611956246014956203143001031092121 : Int) * (8501647502903057082441 : Int) * (759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441 : Int) = (5224110767667638012410250302772140437959839420918777523912446428468256978847518162547361 : Int) * 144680310505024604295642592172192967212226131658429425711094843625781110681 * 5249724073238521703589961 := rfl
  have hBridge15 : (q11EdgeS002G037082F03LogP3 * (q11EdgeS002G037082F03LogY ^ 2)) = N3.frac (5224110767667638012410250302772140437959839420918777523912446428468256978847518162547361) (759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5224110767667638012410250302772140437959839420918777523912446428468256978847518162547361 : Int) * 759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441 = (5224110767667638012410250302772140437959839420918777523912446428468256978847518162547361 : Int) * 759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441 := rfl
  have hBridge19 : (q11EdgeS002G037082F03LogP3 * (q11EdgeS002G037082F03LogY ^ 2)) = q11EdgeS002G037082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 3 q11EdgeS002G037082F03LogP3 q11EdgeS002G037082F03LogP4 q11EdgeS002G037082F03LogP3_exact hBridge19
theorem q11EdgeS002G037082F03LogP5_exact : (q11EdgeS002G037082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F03LogP5 := by
  have hBridge1 : q11EdgeS002G037082F03LogP5 = N3.frac (44413548262830547302646399463618420218358400827495980034847765619672718613732324377419078404825999021143988201) (3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801) := rfl
  have hBridge2 : q11EdgeS002G037082F03LogP4 = N3.frac (5224110767667638012410250302772140437959839420918777523912446428468256978847518162547361) (759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441) := rfl
  have hBridge3 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt4 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge8 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge10 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge9.trans hBridge8
  have hInt11 : (759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5224110767667638012410250302772140437959839420918777523912446428468256978847518162547361 : Int) * (8501647502903057082441 : Int) * (3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801 : Int) = (44413548262830547302646399463618420218358400827495980034847765619672718613732324377419078404825999021143988201 : Int) * 759531708981851846765717124469835388314430758391506844000862685553694710688806353978173059581473441 * 5249724073238521703589961 := rfl
  have hBridge15 : (q11EdgeS002G037082F03LogP4 * (q11EdgeS002G037082F03LogY ^ 2)) = N3.frac (44413548262830547302646399463618420218358400827495980034847765619672718613732324377419078404825999021143988201) (3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44413548262830547302646399463618420218358400827495980034847765619672718613732324377419078404825999021143988201 : Int) * 3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801 = (44413548262830547302646399463618420218358400827495980034847765619672718613732324377419078404825999021143988201 : Int) * 3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801 := rfl
  have hBridge19 : (q11EdgeS002G037082F03LogP4 * (q11EdgeS002G037082F03LogY ^ 2)) = q11EdgeS002G037082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 4 q11EdgeS002G037082F03LogP4 q11EdgeS002G037082F03LogP5 q11EdgeS002G037082F03LogP4_exact hBridge19
theorem q11EdgeS002G037082F03LogP6_exact : (q11EdgeS002G037082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F03LogP6 := by
  have hBridge1 : q11EdgeS002G037082F03LogP6 = N3.frac (377588331683757731239920897880664781868481670823092195176066339392697658990075750144538480017536594008596427441646535756961988278641) (20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761) := rfl
  have hBridge2 : q11EdgeS002G037082F03LogP5 = N3.frac (44413548262830547302646399463618420218358400827495980034847765619672718613732324377419078404825999021143988201) (3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801) := rfl
  have hBridge3 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hInt4 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge8 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge10 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge9.trans hBridge8
  have hInt11 : (3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44413548262830547302646399463618420218358400827495980034847765619672718613732324377419078404825999021143988201 : Int) * (8501647502903057082441 : Int) * (20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761 : Int) = (377588331683757731239920897880664781868481670823092195176066339392697658990075750144538480017536594008596427441646535756961988278641 : Int) * 3987331897030022757242438164584528388296127395039313117188078110937313327216810839282104107245697976427255661800335675725801 * 5249724073238521703589961 := rfl
  have hBridge15 : (q11EdgeS002G037082F03LogP5 * (q11EdgeS002G037082F03LogY ^ 2)) = N3.frac (377588331683757731239920897880664781868481670823092195176066339392697658990075750144538480017536594008596427441646535756961988278641) (20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (377588331683757731239920897880664781868481670823092195176066339392697658990075750144538480017536594008596427441646535756961988278641 : Int) * 20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761 = (377588331683757731239920897880664781868481670823092195176066339392697658990075750144538480017536594008596427441646535756961988278641 : Int) * 20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761 := rfl
  have hBridge19 : (q11EdgeS002G037082F03LogP5 * (q11EdgeS002G037082F03LogY ^ 2)) = q11EdgeS002G037082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03LogY ^ 2) 5 q11EdgeS002G037082F03LogP5 q11EdgeS002G037082F03LogP6 q11EdgeS002G037082F03LogP5_exact hBridge19
def q11EdgeS002G037082F03LogPositive : QI := ⟨((487394824883 : Rat) / 137438953472), ((3899158599065 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082F03LogPositive_exact : logPos q11EdgeS002G037082F03LogArgument q11EdgeS002G037082F03LogK = q11EdgeS002G037082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082F03LogArgument q11EdgeS002G037082F03LogK q11EdgeS002G037082F03LogDown q11EdgeS002G037082F03LogUp q11EdgeS002G037082F03LogY q11EdgeS002G037082F03LogH0 q11EdgeS002G037082F03LogP6 q11EdgeS002G037082F03LogPositive
    q11EdgeS002G037082F03LogDown_exact q11EdgeS002G037082F03LogUp_exact q11EdgeS002G037082F03LogY_exact q11EdgeS002G037082F03LogH0_exact q11EdgeS002G037082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F03LogDown = N3.frac (1191716006755) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082F03LogUp = N3.frac (297929001689) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G037082F03LogY = N3.frac (92204378979) (2291227634531) := rfl
  have hBridge7 : q11EdgeS002G037082F03LogH0 = N3.frac (1535952269587254947733287618238018129507234125771135903608594097205198879347575925941003508245706545643327645919691714746980332) (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385) := rfl
  have hBridge8 : q11EdgeS002G037082F03LogP6 = N3.frac (377588331683757731239920897880664781868481670823092195176066339392697658990075750144538480017536594008596427441646535756961988278641) (20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1191716006755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1191716006754 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2291227634531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291227634530 rfl
  have hInt15 : (0 : Int) * 2291227634531 ≤ (92204378979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92204378979 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G037082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92204378979 : Int) * (1535952269587254947733287618238018129507234125771135903608594097205198879347575925941003508245706545643327645919691714746980332 : Int) * (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 : Int) = (141621525158678431109092888565626495838957717854683565475640423820090522200429986940441124669855677784118343627047177865376937627587241028 : Int) * 2291227634531 * 1535122780356558761538338693365043429494009047090135550117410072710865630978472173123610081289593720924493429793129235154433385 := rfl
  have hBridge21 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0) = N3.frac (141621525158678431109092888565626495838957717854683565475640423820090522200429986940441124669855677784118343627047177865376937627587241028) (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (141621525158678431109092888565626495838957717854683565475640423820090522200429986940441124669855677784118343627047177865376937627587241028 : Int) * (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 : Int) = (283243050317356862218185777131252991677915435709367130951280847640181044400859973880882249339711355568236687254094355730753875255174482056 : Int) * 1 * 3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) = N3.frac (283243050317356862218185777131252991677915435709367130951280847640181044400859973880882249339711355568236687254094355730753875255174482056) (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47960875575071335497137456038346529314991258522522216442572721241498546845726054452487633625402602042750402732128974233667210843426132286730002464109803934151091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92204378979 : Int) * (377588331683757731239920897880664781868481670823092195176066339392697658990075750144538480017536594008596427441646535756961988278641 : Int) * (47960875575071335497137456038346529314991258522522216442572721241498546845726054452487633625402602042750402732128974233667210843426132286730002464109803934151091 : Int) = (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539 : Int) * 2291227634531 * 20932392247830332869291654713323285914164473499057353379744226058358705536081004604725634249352498101174798523054630816278467545744634651145972283761 := rfl
  have hBridge31 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) = N3.frac (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539) (47960875575071335497137456038346529314991258522522216442572721241498546845726054452487633625402602042750402732128974233667210843426132286730002464109803934151091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2291227634531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92204378979 : Int) * (92204378979 : Int) * (5249724073238521703589961 : Int) = (8501647502903057082441 : Int) * 2291227634531 * 2291227634531 := rfl
  have hBridge36 : (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) = N3.frac (8501647502903057082441) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G037082F03LogY ^ 2) = (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogY) := pow_two q11EdgeS002G037082F03LogY
  have hBridge38 : (q11EdgeS002G037082F03LogY ^ 2) = N3.frac (8501647502903057082441) (5249724073238521703589961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5249724073238521703589961 - (8501647502903057082441 : Int) * 1) * (5249724073238521703589961 : Int) = (5241222425735618646507520 : Int) * 1 * 5249724073238521703589961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2)) = N3.frac (5241222425735618646507520) (5249724073238521703589961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47960875575071335497137456038346529314991258522522216442572721241498546845726054452487633625402602042750402732128974233667210843426132286730002464109803934151091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5249724073238521703589961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47883205500914787833024938030294017862328485909504165469119194761348305699624341726239215186918961208017434982878138896271250385500887245824222547414053153669120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5241222425735618646507520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539 : Int) * 5249724073238521703589961 * (47883205500914787833024938030294017862328485909504165469119194761348305699624341726239215186918961208017434982878138896271250385500887245824222547414053153669120 : Int) = (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539 : Int) * 47960875575071335497137456038346529314991258522522216442572721241498546845726054452487633625402602042750402732128974233667210843426132286730002464109803934151091 * (5241222425735618646507520 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))) = N3.frac (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539) (47883205500914787833024938030294017862328485909504165469119194761348305699624341726239215186918961208017434982878138896271250385500887245824222547414053153669120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47883205500914787833024938030294017862328485909504165469119194761348305699624341726239215186918961208017434982878138896271250385500887245824222547414053153669120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539 : Int) * (23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560 : Int) = (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539 : Int) * 1 * 47883205500914787833024938030294017862328485909504165469119194761348305699624341726239215186918961208017434982878138896271250385500887245824222547414053153669120 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2)))) = N3.frac (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539) (23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G037082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G037082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G037082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G037082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((297929001689 : Int) * 1099511627776 - (1191716006755 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G037082F03LogUp - q11EdgeS002G037082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1191716006755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1191716006755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1191716006755 : Int) = (1 : Int) * 1099511627776 * (1191716006755 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G037082F03LogUp - q11EdgeS002G037082F03LogDown) / q11EdgeS002G037082F03LogDown) = N3.frac (1) (1191716006755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((283243050317356862218185777131252991677915435709367130951280847640181044400859973880882249339711355568236687254094355730753875255174482056 : Int) * 23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560 - (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539 : Int) * 3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435) * (1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120 : Int) = (148453982725709299548492679898167638784184408205329616138307928328983902230419089664742612879088185231167913383180888640882425421198007149760755974859079569165609 : Int) * 3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 * 23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) = N3.frac (148453982725709299548492679898167638784184408205329616138307928328983902230419089664742612879088185231167913383180888640882425421198007149760755974859079569165609) (1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G037082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((148453982725709299548492679898167638784184408205329616138307928328983902230419089664742612879088185231167913383180888640882425421198007149760755974859079569165609 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120) * (35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 : Int) = (124693869474096917495089615398453447412267847679245136863366811224841108761311864494450445132849989233650794707845381539205092733651132748079920572011768728300569172471732313029 : Int) * 1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) + ((q11EdgeS002G037082F03LogK : Rat) * L2.lo)) = N3.frac (124693869474096917495089615398453447412267847679245136863366811224841108761311864494450445132849989233650794707845381539205092733651132748079920572011768728300569172471732313029) (35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (368700682357043866314292022833263937539929341503182074112217799662381953887107431292041956939276001301734249368161669501288627968356831792846513615088209283252224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((283243050317356862218185777131252991677915435709367130951280847640181044400859973880882249339711355568236687254094355730753875255174482056 : Int) * 23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560 + (34815297632617551030066894042170773463859851711887519628671056387809531654687050866244740038585562679969485779695052590697397804941170615087539 : Int) * 3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435) * (368700682357043866314292022833263937539929341503182074112217799662381953887107431292041956939276001301734249368161669501288627968356831792846513615088209283252224 : Int) = (29690796545141860982009703064254099482897218139925745914545018391932385009152354677482097540178803726571575865071508271236647098847221223432003587159870858529323 : Int) * 3517315736751010003950790667066297801443642227200244665239663880217429374368191552210416240020340443179857639604362618139273653191165217435 * 23941602750457393916512469015147008931164242954752082734559597380674152849812170863119607593459480604008717491439069448135625192750443622912111273707026576834560 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) = N3.frac (29690796545141860982009703064254099482897218139925745914545018391932385009152354677482097540178803726571575865071508271236647098847221223432003587159870858529323) (368700682357043866314292022833263937539929341503182074112217799662381953887107431292041956939276001301734249368161669501288627968356831792846513615088209283252224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (368700682357043866314292022833263937539929341503182074112217799662381953887107431292041956939276001301734249368161669501288627968356831792846513615088209283252224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1191716006755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((29690796545141860982009703064254099482897218139925745914545018391932385009152354677482097540178803726571575865071508271236647098847221223432003587159870858529323 : Int) * 1191716006755 + (1 : Int) * 368700682357043866314292022833263937539929341503182074112217799662381953887107431292041956939276001301734249368161669501288627968356831792846513615088209283252224) * (1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120 : Int) = (148453982727256236730495412807292895029425408287698837215907136373655174261000564609897642734945317373228787339769689560526172256996617268637829201848998222836439 : Int) * 368700682357043866314292022833263937539929341503182074112217799662381953887107431292041956939276001301734249368161669501288627968356831792846513615088209283252224 * 1191716006755 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) + ((q11EdgeS002G037082F03LogUp - q11EdgeS002G037082F03LogDown) / q11EdgeS002G037082F03LogDown)) = N3.frac (148453982727256236730495412807292895029425408287698837215907136373655174261000564609897642734945317373228787339769689560526172256996617268637829201848998222836439) (1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G037082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((148453982727256236730495412807292895029425408287698837215907136373655174261000564609897642734945317373228787339769689560526172256996617268637829201848998222836439 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120) * (35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 : Int) = (124693869474126422980456822925004719859913002644706883451427141455215460718316162131182824639972693127776960534262745677850018863373778543070637294999875254646623113061202322491 : Int) * 1843503411785219331571460114166319687699646707515910370561088998311909769435537156460209784696380006508671246840808347506443139841784158964232568075441046416261120 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) + ((q11EdgeS002G037082F03LogUp - q11EdgeS002G037082F03LogDown) / q11EdgeS002G037082F03LogDown)) + ((q11EdgeS002G037082F03LogK : Rat) * L2.hi)) = N3.frac (124693869474126422980456822925004719859913002644706883451427141455215460718316162131182824639972693127776960534262745677850018863373778543070637294999875254646623113061202322491) (35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899158599064 : Int) * 35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 ≤ (124693869474096917495089615398453447412267847679245136863366811224841108761311864494450445132849989233650794707845381539205092733651132748079920572011768728300569172471732313029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2291157964857316617130606095252664946018833185136836534866995529221208077452078140514515836544286192886209789418720619278021708324181378196610651944670298079684845053363093504 rfl
  have hInt114 : (124693869474096917495089615398453447412267847679245136863366811224841108761311864494450445132849989233650794707845381539205092733651132748079920572011768728300569172471732313029 : Int) * 1099511627776 < ((3899158599064 : Int)+1) * 35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32870879155679856302552089563742385249668398022060550598942837965192354114235260811744734512431467715436529751459734495209495454795786253414880896125112844320315154946636906495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) + ((q11EdgeS002G037082F03LogK : Rat) * L2.lo))) = N3.frac (3899158599064) 1099511627776 := root129_rdn_cert (3899158599064 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899158599065 : Int)-1) * 35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 < (124693869474126422980456822925004719859913002644706883451427141455215460718316162131182824639972693127776960534262745677850018863373778543070637294999875254646623113061202322491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34732782209276613227118914529636739060632883683364654625871793616147667268660599702783260633658839110746516222229596393900035168048712279754096122783467989907051913751105110015 rfl
  have hInt118 : (124693869474126422980456822925004719859913002644706883451427141455215460718316162131182824639972693127776960534262745677850018863373778543070637294999875254646623113061202322491 : Int) * 1099511627776 ≤ (3899158599065 : Int) * 35162037120537172919682695658995050195687231207197387133809833494413562191687338952259250348975753908322739540878455114487517163119967631611491548069783142400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429254911260559692563781129358311135054347523832732507938039878265894923026739249475989715316914797576223318648858720587481995071255351857395425286315152492948086248894889984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) + ((q11EdgeS002G037082F03LogUp - q11EdgeS002G037082F03LogDown) / q11EdgeS002G037082F03LogDown)) + ((q11EdgeS002G037082F03LogK : Rat) * L2.hi))) = N3.frac (3899158599065) 1099511627776 := root129_rup_cert (3899158599065 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G037082F03LogPositive.lo = N3.frac (487394824883) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G037082F03LogPositive.hi = N3.frac (3899158599065) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899158599064 : Int) * 137438953472 = (487394824883 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) + ((q11EdgeS002G037082F03LogK : Rat) * L2.lo))) = q11EdgeS002G037082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899158599065 : Int) * 1099511627776 = (3899158599065 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F03LogY * q11EdgeS002G037082F03LogP6) / ((1 : Rat) - (q11EdgeS002G037082F03LogY ^ 2))))) + ((q11EdgeS002G037082F03LogUp - q11EdgeS002G037082F03LogDown) / q11EdgeS002G037082F03LogDown)) + ((q11EdgeS002G037082F03LogK : Rat) * L2.hi))) = q11EdgeS002G037082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G037082F03LogValue : QI := ⟨((487394824883 : Rat) / 137438953472), ((3899158599065 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082F03LogValue_exact : logI q11EdgeS002G037082F03LogArgument = q11EdgeS002G037082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082F03LogArgument q11EdgeS002G037082F03LogK q11EdgeS002G037082F03LogPositive q11EdgeS002G037082F03LogValue q11EdgeS002G037082F03LogK_exact q11EdgeS002G037082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F03LogArgument = N3.frac (881306681221913838740337322528689903315078601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (881306681221913838740337322528689903315078601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881306681221913838740337322528689903315078600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F03LogPositive.lo = N3.frac (487394824883) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G037082F03LogPositive.hi = N3.frac (3899158599065) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082F03LogValue.lo = N3.frac (487394824883) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G037082F03LogValue.hi = N3.frac (3899158599065) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (487394824883 : Int) * 137438953472 = (487394824883 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G037082F03LogPositive.lo = q11EdgeS002G037082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3899158599065 : Int) * 1099511627776 = (3899158599065 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082F03LogPositive.hi = q11EdgeS002G037082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082F03AtanMagnitude : Rat := ((29668773024838546361949 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082F03AtanReduced : Rat := ((1034692428950000000000 : Rat) / 29668773024838546361949)
def q11EdgeS002G037082F03AtanRatio : Rat := ((1034692428950000000000 : Rat) / 29668773024838546361949)
def q11EdgeS002G037082F03AtanDown : Rat := ((19172622269 : Rat) / 549755813888)
def q11EdgeS002G037082F03AtanUp : Rat := ((38345244539 : Rat) / 1099511627776)
def q11EdgeS002G037082F03AtanIndex : Nat := 0
theorem q11EdgeS002G037082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082F03AtanArgument = q11EdgeS002G037082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082F03AtanArgument = N3.frac (29668773024838546361949) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (29668773024838546361949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29668773024838546361949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082F03AtanMagnitude = N3.frac (29668773024838546361949) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29668773024838546361949 : Int) * 1034692428950000000000 = (29668773024838546361949 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082F03AtanArgument = q11EdgeS002G037082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082F03AtanMagnitude = q11EdgeS002G037082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G037082F03AtanMagnitude = N3.frac (29668773024838546361949) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (29668773024838546361949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28634080595888546361948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (29668773024838546361949 : Int) = (1034692428950000000000 : Int) * 1 * (29668773024838546361949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082F03AtanMagnitude) = N3.frac (1034692428950000000000) (29668773024838546361949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082F03AtanReduced = N3.frac (1034692428950000000000) (29668773024838546361949) := rfl
  have hInt14 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 29668773024838546361949 = (1034692428950000000000 : Int) * 29668773024838546361949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082F03AtanMagnitude) = q11EdgeS002G037082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082F03AtanIndex_exact : atIdx q11EdgeS002G037082F03AtanReduced = q11EdgeS002G037082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G037082F03AtanReduced = N3.frac (1034692428950000000000) (29668773024838546361949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29668773024838546361949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29668773024838546361948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1034692428950000000000 : Int) * 8 < (1 : Int) * 29668773024838546361949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21391233593238546361948 rfl
  have hBridge13 : q11EdgeS002G037082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082F03AtanIndex]
theorem q11EdgeS002G037082F03AtanRatio_exact : (q11EdgeS002G037082F03AtanReduced - (q11EdgeS002G037082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082F03AtanReduced * ((q11EdgeS002G037082F03AtanIndex : Rat) / 4)) = q11EdgeS002G037082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G037082F03AtanReduced = N3.frac (1034692428950000000000) (29668773024838546361949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 1 - (0 : Int) * 29668773024838546361949) * (29668773024838546361949 : Int) = (1034692428950000000000 : Int) * 29668773024838546361949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082F03AtanReduced - ((q11EdgeS002G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1034692428950000000000) (29668773024838546361949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29668773024838546361949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082F03AtanReduced * ((q11EdgeS002G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082F03AtanReduced * ((q11EdgeS002G037082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1034692428950000000000 : Int) * 1 * (29668773024838546361949 : Int) = (1034692428950000000000 : Int) * 29668773024838546361949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F03AtanReduced - ((q11EdgeS002G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F03AtanReduced * ((q11EdgeS002G037082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1034692428950000000000) (29668773024838546361949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082F03AtanRatio = N3.frac (1034692428950000000000) (29668773024838546361949) := rfl
  have hInt35 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29668773024838546361949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1034692428950000000000 : Int) * 29668773024838546361949 = (1034692428950000000000 : Int) * 29668773024838546361949 := rfl
  have hBridge38 : ((q11EdgeS002G037082F03AtanReduced - ((q11EdgeS002G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F03AtanReduced * ((q11EdgeS002G037082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082F03AtanDown_exact : rdn q11EdgeS002G037082F03AtanRatio = q11EdgeS002G037082F03AtanDown := by
  have hBridge1 : q11EdgeS002G037082F03AtanRatio = N3.frac (1034692428950000000000) (29668773024838546361949) := rfl
  have hInt2 : 0 < (29668773024838546361949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38345244538 : Int) * 29668773024838546361949 ≤ (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22465718297815336715438 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 < ((38345244538 : Int)+1) * 29668773024838546361949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7203054727023209646510 rfl
  have hBridge5 : (rdn q11EdgeS002G037082F03AtanRatio) = N3.frac (38345244538) 1099511627776 := root129_rdn_cert (38345244538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38345244538 : Int) * 549755813888 = (19172622269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082F03AtanRatio) = q11EdgeS002G037082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082F03AtanUp_exact : rup q11EdgeS002G037082F03AtanRatio = q11EdgeS002G037082F03AtanUp := by
  have hBridge1 : q11EdgeS002G037082F03AtanRatio = N3.frac (1034692428950000000000) (29668773024838546361949) := rfl
  have hInt2 : 0 < (29668773024838546361949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38345244539 : Int)-1) * 29668773024838546361949 < (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22465718297815336715437 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 ≤ (38345244539 : Int) * 29668773024838546361949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7203054727023209646511 rfl
  have hBridge5 : (rup q11EdgeS002G037082F03AtanRatio) = N3.frac (38345244539) 1099511627776 := root129_rup_cert (38345244539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F03AtanUp = N3.frac (38345244539) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38345244539 : Int) * 1099511627776 = (38345244539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082F03AtanRatio) = q11EdgeS002G037082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082F03AtanH0 : Rat := ((8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G037082F03AtanH1 : Rat := ((9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G037082F03AtanH2 : Rat := ((19115035947536426450151055319332876067831422786379047363028871252357262717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G037082F03AtanH3 : Rat := ((9034495417535379171708171732104301047269019310319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G037082F03AtanH4 : Rat := ((3321237698938202438066735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G037082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F03AtanP1 : Rat := ((367589444669754708361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G037082F03AtanP2 : Rat := ((135121999832618658174175651939728163306321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G037082F03AtanP3 : Rat := ((49669420881138981213321883275234359567391418040367202862849881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G037082F03AtanP4 : Rat := ((18257954838766196687638438474213353064097363873814998971350566091013510330478555041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G037082F03AtanP5 : Rat := ((6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G037082F03AtanP6 : Rat := ((2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G037082F03AtanH6_exact : hsum (-q11EdgeS002G037082F03AtanDown ^ 2) 6 0 = q11EdgeS002G037082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge8 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (-367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082F03AtanH5_exact : hsum (-q11EdgeS002G037082F03AtanDown ^ 2) 5 1 = q11EdgeS002G037082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge8 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (-367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-367589444669754708361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH6)) = q11EdgeS002G037082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F03AtanDown ^ 2) 5 0 q11EdgeS002G037082F03AtanH6 q11EdgeS002G037082F03AtanH5 q11EdgeS002G037082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36fd45a53d257ce7 : q11EdgeS002G037082F03AtanH4 = N3.frac (3321237698938202438066735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanH4_exact : hsum (-q11EdgeS002G037082F03AtanDown ^ 2) 4 2 = q11EdgeS002G037082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge8 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (-367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F03AtanH4 = N3.frac (3321237698938202438066735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36fd45a53d257ce7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-367589444669754708361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-367589444669754708361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH5) = N3.frac (-367589444669754708361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-367589444669754708361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321237698938202438066735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH5)) = N3.frac (3321237698938202438066735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321237698938202438066735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321237698938202438066735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH5)) = q11EdgeS002G037082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F03AtanDown ^ 2) 4 1 q11EdgeS002G037082F03AtanH5 q11EdgeS002G037082F03AtanH4 q11EdgeS002G037082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_22d923a42fac3ac1 : q11EdgeS002G037082F03AtanH3 = N3.frac (9034495417535379171708171732104301047269019310319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanH3_exact : hsum (-q11EdgeS002G037082F03AtanDown ^ 2) 3 3 = q11EdgeS002G037082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge8 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (-367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F03AtanH3 = N3.frac (9034495417535379171708171732104301047269019310319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_22d923a42fac3ac1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F03AtanH4 = N3.frac (3321237698938202438066735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36fd45a53d257ce7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-367589444669754708361 : Int) * (3321237698938202438066735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1220851921368947811018310046814305264580471335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH4) = N3.frac (-1220851921368947811018310046814305264580471335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1220851921368947811018310046814305264580471335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9034495417535379171708171732104301047269019310319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH4)) = N3.frac (9034495417535379171708171732104301047269019310319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9034495417535379171708171732104301047269019310319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9034495417535379171708171732104301047269019310319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH4)) = q11EdgeS002G037082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F03AtanDown ^ 2) 3 2 q11EdgeS002G037082F03AtanH4 q11EdgeS002G037082F03AtanH3 q11EdgeS002G037082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f01c7a10acfdc84 : q11EdgeS002G037082F03AtanH2 = N3.frac (19115035947536426450151055319332876067831422786379047363028871252357262717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanH2_exact : hsum (-q11EdgeS002G037082F03AtanDown ^ 2) 2 4 = q11EdgeS002G037082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge8 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (-367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F03AtanH2 = N3.frac (19115035947536426450151055319332876067831422786379047363028871252357262717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f01c7a10acfdc84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F03AtanH3 = N3.frac (9034495417535379171708171732104301047269019310319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_22d923a42fac3ac1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-367589444669754708361 : Int) * (9034495417535379171708171732104301047269019310319 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3320985153403273723617586179807697272610256895452833576329179202877159 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH3) = N3.frac (-3320985153403273723617586179807697272610256895452833576329179202877159) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3320985153403273723617586179807697272610256895452833576329179202877159 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19115035947536426450151055319332876067831422786379047363028871252357262717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH3)) = N3.frac (19115035947536426450151055319332876067831422786379047363028871252357262717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19115035947536426450151055319332876067831422786379047363028871252357262717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19115035947536426450151055319332876067831422786379047363028871252357262717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH3)) = q11EdgeS002G037082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F03AtanDown ^ 2) 2 3 q11EdgeS002G037082F03AtanH3 q11EdgeS002G037082F03AtanH2 q11EdgeS002G037082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0e5f6d920a322ca5 : q11EdgeS002G037082F03AtanH1 = N3.frac (9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanH1_exact : hsum (-q11EdgeS002G037082F03AtanDown ^ 2) 1 5 = q11EdgeS002G037082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge8 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (-367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F03AtanH1 = N3.frac (9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e5f6d920a322ca5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F03AtanH2 = N3.frac (19115035947536426450151055319332876067831422786379047363028871252357262717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f01c7a10acfdc84
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-367589444669754708361 : Int) * (19115035947536426450151055319332876067831422786379047363028871252357262717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-7026485448797313494910210734391860924491227123663795815428437809427997650749514672804593476837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH2) = N3.frac (-7026485448797313494910210734391860924491227123663795815428437809427997650749514672804593476837) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-7026485448797313494910210734391860924491227123663795815428437809427997650749514672804593476837 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH2)) = N3.frac (9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH2)) = q11EdgeS002G037082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F03AtanDown ^ 2) 1 4 q11EdgeS002G037082F03AtanH2 q11EdgeS002G037082F03AtanH1 q11EdgeS002G037082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73e5015ec8caac92 : q11EdgeS002G037082F03AtanH0 = N3.frac (8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanH0_exact : hsum (-q11EdgeS002G037082F03AtanDown ^ 2) 0 6 = q11EdgeS002G037082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge8 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (-367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F03AtanH0 = N3.frac (8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73e5015ec8caac92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F03AtanH1 = N3.frac (9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e5f6d920a322ca5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-367589444669754708361 : Int) * (9629946274272496222310754127647767093630679567102640693594075691232227405773624841876106384694043 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3539866603159400249308784729819961086065904660140888757597091492525041072468489096368171576391089748257060843678993523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH1) = N3.frac (-3539866603159400249308784729819961086065904660140888757597091492525041072468489096368171576391089748257060843678993523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3539866603159400249308784729819961086065904660140888757597091492525041072468489096368171576391089748257060843678993523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH1)) = N3.frac (8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F03AtanDown ^ 2)) * q11EdgeS002G037082F03AtanH1)) = q11EdgeS002G037082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F03AtanDown ^ 2) 0 5 q11EdgeS002G037082F03AtanH1 q11EdgeS002G037082F03AtanH0 q11EdgeS002G037082F03AtanH1_exact hBridge33
theorem q11EdgeS002G037082F03AtanP0_exact : (q11EdgeS002G037082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_237f28f5507b85cd : q11EdgeS002G037082F03AtanP1 = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanP1_exact : (q11EdgeS002G037082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G037082F03AtanP1 = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_237f28f5507b85cd
  have hBridge2 : q11EdgeS002G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge10 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (367589444669754708361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F03AtanP0 * (q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367589444669754708361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (367589444669754708361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F03AtanP0 * (q11EdgeS002G037082F03AtanDown ^ 2)) = q11EdgeS002G037082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03AtanDown ^ 2) 0 q11EdgeS002G037082F03AtanP0 q11EdgeS002G037082F03AtanP1 q11EdgeS002G037082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df8d5b59533e9b3b : q11EdgeS002G037082F03AtanP2 = N3.frac (135121999832618658174175651939728163306321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanP2_exact : (q11EdgeS002G037082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G037082F03AtanP2 = N3.frac (135121999832618658174175651939728163306321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_df8d5b59533e9b3b
  have hBridge2 : q11EdgeS002G037082F03AtanP1 = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_237f28f5507b85cd
  have hBridge3 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge10 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (367589444669754708361 : Int) * (367589444669754708361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (135121999832618658174175651939728163306321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F03AtanP1 * (q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (135121999832618658174175651939728163306321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135121999832618658174175651939728163306321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (135121999832618658174175651939728163306321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F03AtanP1 * (q11EdgeS002G037082F03AtanDown ^ 2)) = q11EdgeS002G037082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03AtanDown ^ 2) 1 q11EdgeS002G037082F03AtanP1 q11EdgeS002G037082F03AtanP2 q11EdgeS002G037082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e9ddf8491d5fda8 : q11EdgeS002G037082F03AtanP3 = N3.frac (49669420881138981213321883275234359567391418040367202862849881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanP3_exact : (q11EdgeS002G037082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G037082F03AtanP3 = N3.frac (49669420881138981213321883275234359567391418040367202862849881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e9ddf8491d5fda8
  have hBridge2 : q11EdgeS002G037082F03AtanP2 = N3.frac (135121999832618658174175651939728163306321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_df8d5b59533e9b3b
  have hBridge3 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge10 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135121999832618658174175651939728163306321 : Int) * (367589444669754708361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (49669420881138981213321883275234359567391418040367202862849881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F03AtanP2 * (q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (49669420881138981213321883275234359567391418040367202862849881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49669420881138981213321883275234359567391418040367202862849881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (49669420881138981213321883275234359567391418040367202862849881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F03AtanP2 * (q11EdgeS002G037082F03AtanDown ^ 2)) = q11EdgeS002G037082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03AtanDown ^ 2) 2 q11EdgeS002G037082F03AtanP2 q11EdgeS002G037082F03AtanP3 q11EdgeS002G037082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_96e59b1327eb55e3 : q11EdgeS002G037082F03AtanP4 = N3.frac (18257954838766196687638438474213353064097363873814998971350566091013510330478555041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanP4_exact : (q11EdgeS002G037082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G037082F03AtanP4 = N3.frac (18257954838766196687638438474213353064097363873814998971350566091013510330478555041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96e59b1327eb55e3
  have hBridge2 : q11EdgeS002G037082F03AtanP3 = N3.frac (49669420881138981213321883275234359567391418040367202862849881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e9ddf8491d5fda8
  have hBridge3 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge10 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49669420881138981213321883275234359567391418040367202862849881 : Int) * (367589444669754708361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (18257954838766196687638438474213353064097363873814998971350566091013510330478555041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F03AtanP3 * (q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (18257954838766196687638438474213353064097363873814998971350566091013510330478555041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18257954838766196687638438474213353064097363873814998971350566091013510330478555041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (18257954838766196687638438474213353064097363873814998971350566091013510330478555041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F03AtanP3 * (q11EdgeS002G037082F03AtanDown ^ 2)) = q11EdgeS002G037082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03AtanDown ^ 2) 3 q11EdgeS002G037082F03AtanP3 q11EdgeS002G037082F03AtanP4 q11EdgeS002G037082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f339db7aa5be50cb : q11EdgeS002G037082F03AtanP5 = N3.frac (6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanP5_exact : (q11EdgeS002G037082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G037082F03AtanP5 = N3.frac (6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f339db7aa5be50cb
  have hBridge2 : q11EdgeS002G037082F03AtanP4 = N3.frac (18257954838766196687638438474213353064097363873814998971350566091013510330478555041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96e59b1327eb55e3
  have hBridge3 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge10 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18257954838766196687638438474213353064097363873814998971350566091013510330478555041 : Int) * (367589444669754708361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F03AtanP4 * (q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F03AtanP4 * (q11EdgeS002G037082F03AtanDown ^ 2)) = q11EdgeS002G037082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03AtanDown ^ 2) 4 q11EdgeS002G037082F03AtanP4 q11EdgeS002G037082F03AtanP5 q11EdgeS002G037082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b8af49bc0a43d9d9 : q11EdgeS002G037082F03AtanP6 = N3.frac (2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanP6_exact : (q11EdgeS002G037082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G037082F03AtanP6 = N3.frac (2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b8af49bc0a43d9d9
  have hBridge2 : q11EdgeS002G037082F03AtanP5 = N3.frac (6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f339db7aa5be50cb
  have hBridge3 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19172622269 : Int) * (19172622269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (367589444669754708361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F03AtanDown ^ 2) = (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanDown) := pow_two q11EdgeS002G037082F03AtanDown
  have hBridge10 : (q11EdgeS002G037082F03AtanDown ^ 2) = N3.frac (367589444669754708361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6711431479987527104709818111358741364317452448577797311755188359005323045447877695745112565049641397801 : Int) * (367589444669754708361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F03AtanP5 * (q11EdgeS002G037082F03AtanDown ^ 2)) = N3.frac (2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F03AtanP5 * (q11EdgeS002G037082F03AtanDown ^ 2)) = q11EdgeS002G037082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F03AtanDown ^ 2) 5 q11EdgeS002G037082F03AtanP5 q11EdgeS002G037082F03AtanP6 q11EdgeS002G037082F03AtanP5_exact hBridge19
def q11EdgeS002G037082F03AtanSeries : QI := ⟨((657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Rat) / (45045 * 2 ^ 507)), ((657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G037082F03AtanShifted : QI := ⟨((657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Rat) / (45045 * 2 ^ 507)), ((657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G037082F03AtanPositive : QI := ⟨((552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471 : Rat) / (859165191650390625 * 2 ^ 507)), ((552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G037082F03AtanValue : QI := ⟨((422194779031 : Rat) / 274877906944), ((844389558063 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ebf8ff305bcb2ae2 : q11EdgeS002G037082F03AtanSeries.lo = N3.frac (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcb1a2806fe85e0e : q11EdgeS002G037082F03AtanSeries.hi = N3.frac (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanSeries_exact : atser q11EdgeS002G037082F03AtanRatio = q11EdgeS002G037082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082F03AtanRatio q11EdgeS002G037082F03AtanDown q11EdgeS002G037082F03AtanUp q11EdgeS002G037082F03AtanH0 q11EdgeS002G037082F03AtanP6 q11EdgeS002G037082F03AtanSeries
    q11EdgeS002G037082F03AtanDown_exact q11EdgeS002G037082F03AtanUp_exact q11EdgeS002G037082F03AtanH0_exact q11EdgeS002G037082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F03AtanDown = N3.frac (19172622269) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G037082F03AtanUp = N3.frac (38345244539) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082F03AtanH0 = N3.frac (8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73e5015ec8caac92
  have hBridge7 : q11EdgeS002G037082F03AtanP6 = N3.frac (2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b8af49bc0a43d9d9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (19172622269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19172622269 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19172622269 : Int) * (8734249027509280309865691147878027836328417075958276564326616453833006218974752936090859513106887802757020762286760522637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (167458457407816021273094170500882448590592096428037517772069297612180505441130838491268746908343614464423735863114500160180224803353 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanH0) = N3.frac (167458457407816021273094170500882448590592096428037517772069297612180505441130838491268746908343614464423735863114500160180224803353) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19172622269 : Int) * (2467051370667725048919092644827996761355683428975613721092492340756405067730804397509482768244176070412991628515841141714161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (47299844048030998672475310021503358381427854740092131486959873661098188105960073688973437461110056157157035323793391292895308021251309 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanP6) = N3.frac (47299844048030998672475310021503358381427854740092131486959873661098188105960073688973437461110056157157035323793391292895308021251309) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (47299844048030998672475310021503358381427854740092131486959873661098188105960073688973437461110056157157035323793391292895308021251309 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (47299844048030998672475310021503358381427854740092131486959873661098188105960073688973437461110056157157035323793391292895308021251309 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanP6) / (13 : Rat)) = N3.frac (47299844048030998672475310021503358381427854740092131486959873661098188105960073688973437461110056157157035323793391292895308021251309) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((167458457407816021273094170500882448590592096428037517772069297612180505441130838491268746908343614464423735863114500160180224803353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (47299844048030998672475310021503358381427854740092131486959873661098188105960073688973437461110056157157035323793391292895308021251309 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanH0) - ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanP6) / (13 : Rat))) = N3.frac (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((167458457407816021273094170500882448590592096428037517772069297612180505441130838491268746908343614464423735863114500160180224803353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (47299844048030998672475310021503358381427854740092131486959873661098188105960073688973437461110056157157035323793391292895308021251309 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (657945771837722725641248215253146613654318080736267694028266588629614494970254716969132836823477740155996608607517732529143732928108278824167433359888262101 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanH0) + ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanP6) / (13 : Rat))) = N3.frac (657945771837722725641248215253146613654318080736267694028266588629614494970254716969132836823477740155996608607517732529143732928108278824167433359888262101) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38345244539 : Int) * 549755813888 - (19172622269 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G037082F03AtanUp - q11EdgeS002G037082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((657945771837722725641248215253146613654318080736267694028266588629614494970254716969132836823477740155996608607517732529143732928108278824167433359888262101 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanH0) + ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F03AtanUp - q11EdgeS002G037082F03AtanDown)) = N3.frac (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082F03AtanSeries.lo = N3.frac (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ebf8ff305bcb2ae2
  have hBridge52 : q11EdgeS002G037082F03AtanSeries.hi = N3.frac (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcb1a2806fe85e0e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanH0) - ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanP6) / (13 : Rat))) = q11EdgeS002G037082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanH0) + ((q11EdgeS002G037082F03AtanDown * q11EdgeS002G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F03AtanUp - q11EdgeS002G037082F03AtanDown)) = q11EdgeS002G037082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cbd6334632888471 : q11EdgeS002G037082F03AtanShifted.lo = N3.frac (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d178a0b68d8c3bf : q11EdgeS002G037082F03AtanShifted.hi = N3.frac (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanShifted_exact : atanS q11EdgeS002G037082F03AtanReduced = q11EdgeS002G037082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082F03AtanReduced q11EdgeS002G037082F03AtanRatio q11EdgeS002G037082F03AtanIndex q11EdgeS002G037082F03AtanSeries q11EdgeS002G037082F03AtanShifted
    q11EdgeS002G037082F03AtanIndex_exact q11EdgeS002G037082F03AtanRatio_exact q11EdgeS002G037082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F03AtanSeries.lo = N3.frac (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ebf8ff305bcb2ae2
  have hBridge5 : q11EdgeS002G037082F03AtanSeries.hi = N3.frac (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcb1a2806fe85e0e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082F03AtanSeries.lo) = N3.frac (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082F03AtanSeries.hi) = N3.frac (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082F03AtanShifted.lo = N3.frac (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbd6334632888471
  have hBridge17 : q11EdgeS002G037082F03AtanShifted.hi = N3.frac (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d178a0b68d8c3bf
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082F03AtanSeries.lo) = q11EdgeS002G037082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082F03AtanSeries.hi) = q11EdgeS002G037082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_297be43ab55faa49 : q11EdgeS002G037082F03AtanPositive.lo = N3.frac (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_672de3a53a2197b3 : q11EdgeS002G037082F03AtanPositive.hi = N3.frac (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F03AtanPositive_exact : atanP q11EdgeS002G037082F03AtanMagnitude = q11EdgeS002G037082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082F03AtanMagnitude q11EdgeS002G037082F03AtanReduced q11EdgeS002G037082F03AtanShifted q11EdgeS002G037082F03AtanPositive
    q11EdgeS002G037082F03AtanReduced_exact q11EdgeS002G037082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F03AtanMagnitude = N3.frac (29668773024838546361949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (29668773024838546361949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28634080595888546361948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082F03AtanShifted.lo = N3.frac (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbd6334632888471
  have hBridge24 : q11EdgeS002G037082F03AtanShifted.hi = N3.frac (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d178a0b68d8c3bf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (657945771854888150866954254079145642855494005570550604591785097600616780766925233323519597365264750460256251654501912718641262387132382103522113634744443861 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F03AtanShifted.hi) = N3.frac (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (657945771837722725313460296000291792854064182287249420444971555280776023765622792497722393249174429491410687002025043360045478134220077164402948772616690731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F03AtanShifted.lo) = N3.frac (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082F03AtanPositive.lo = N3.frac (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_297be43ab55faa49
  have hBridge46 : q11EdgeS002G037082F03AtanPositive.hi = N3.frac (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_672de3a53a2197b3
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F03AtanShifted.hi) = q11EdgeS002G037082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F03AtanShifted.lo) = q11EdgeS002G037082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082F03AtanValue_exact : atanI q11EdgeS002G037082F03AtanArgument = q11EdgeS002G037082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082F03AtanArgument q11EdgeS002G037082F03AtanMagnitude q11EdgeS002G037082F03AtanPositive q11EdgeS002G037082F03AtanValue
    q11EdgeS002G037082F03AtanMagnitude_exact q11EdgeS002G037082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F03AtanArgument = N3.frac (29668773024838546361949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (29668773024838546361949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29668773024838546361949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F03AtanPositive.lo = N3.frac (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_297be43ab55faa49
  have hBridge10 : q11EdgeS002G037082F03AtanPositive.hi = N3.frac (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_672de3a53a2197b3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688779116124 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 295498512147748989323082652883356146894321482538078992187195613826937818107910796838400422901271733571135380055919095836319696149926654825557894683126865742201263275114496 rfl
  have hInt13 : (552913887797823866262406265060206687584193801808592136182872319804007209331312043800649566949664899052480508530097008669404070537592405319549001970250753109791959710257471 : Int) * 1099511627776 < ((1688779116124 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64486546281649718037132507989688784286339262002960689068358242803653849028438239598896699434715455781554294471732133164193466255125609652194018220348334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G037082F03AtanPositive.lo) = N3.frac (1688779116124) 1099511627776 := root129_rdn_cert (1688779116124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688779116126 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295498521000998681536445797904999000861453875175793413770741819327811396520266215721117256524157153926166831564741327229869228623516562313677710911948607210190240871350271 rfl
  have hInt17 : (552913887798151270773817204872595491919667168859053040773216494618933491512181305561711560092858742946993913023240507950796497339126846480022438083753976032102899450556097 : Int) * 1099511627776 ≤ (1688779116126 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64486537428400025823769362968045930319206869365246267484812037302780270616082820716179865811830035426522842962909901770643933781535702164074201991526592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G037082F03AtanPositive.hi) = N3.frac (1688779116126) 1099511627776 := root129_rup_cert (1688779116126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082F03AtanValue.lo = N3.frac (422194779031) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G037082F03AtanValue.hi = N3.frac (844389558063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688779116124 : Int) * 274877906944 = (422194779031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082F03AtanPositive.lo) = q11EdgeS002G037082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688779116126 : Int) * 549755813888 = (844389558063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082F03AtanPositive.hi) = q11EdgeS002G037082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082F03 : EV := ⟨⟨((5349879022181 : Rat) / 1099511627776), ((5349879022185 : Rat) / 1099511627776)⟩, ⟨((487394824883 : Rat) / 274877906944), ((3899158599065 : Rat) / 2199023255552)⟩, ⟨((422194779031 : Rat) / 274877906944), ((844389558063 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G037082F03AtU_exact : edge q11EdgeS002G037082F03U q11EdgeS002G037082Y = q11EdgeS002G037082F03 := by
  refine q11Edge082_exact q11EdgeS002G037082F03U q11EdgeS002G037082Y q11EdgeS002G037082F03LogArgument q11EdgeS002G037082F03AtanArgument q11EdgeS002G037082F03LogValue q11EdgeS002G037082F03AtanValue q11EdgeS002G037082F03
    q11EdgeS002G037082F03LogArgument_exact q11EdgeS002G037082F03AtanArgument_exact q11EdgeS002G037082F03LogValue_exact q11EdgeS002G037082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F03U = N3.frac (29668773024838546361949) (5040830206232774005000) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (5040830206232774005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040830206232774004999 rfl
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (29668773024838546361949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29668773024838546361949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082F03LogValue.lo = N3.frac (487394824883) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G037082F03LogValue.hi = N3.frac (3899158599065) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (487394824883 : Int) * (274877906944 : Int) = (487394824883 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.lo) = N3.frac (487394824883) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3899158599065 : Int) * (2199023255552 : Int) = (3899158599065 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.hi) = N3.frac (3899158599065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082F03AtanValue.lo = N3.frac (422194779031) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G037082F03AtanValue.hi = N3.frac (844389558063) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((487394824883 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212516917939 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.lo) - (1 : Rat)) = N3.frac (212516917939) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385612856349356781749372190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29668773024838546361949 : Int) * (212516917939 : Int) * (1385612856349356781749372190720000 : Int) = (6305116202270430165926362625103111 : Int) * 5040830206232774005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.lo) - (1 : Rat))) = N3.frac (6305116202270430165926362625103111) (1385612856349356781749372190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165020088045869971483394048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (422194779031 : Int) * (2165020088045869971483394048 : Int) = (682565220946240495855390625 : Int) * 1008166041246554801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082F03AtanValue.lo) = N3.frac (682565220946240495855390625) (2165020088045869971483394048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385612856349356781749372190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165020088045869971483394048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385612856349356781749372190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6305116202270430165926362625103111 : Int) * 2165020088045869971483394048 + (682565220946240495855390625 : Int) * 1385612856349356781749372190720000) * (1385612856349356781749372190720000 : Int) = (6741957943676024083273812625103111 : Int) * 1385612856349356781749372190720000 * 2165020088045869971483394048 := rfl
  have hBridge57 : ((q11EdgeS002G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F03AtanValue.lo)) = N3.frac (6741957943676024083273812625103111) (1385612856349356781749372190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3899158599065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1700135343513 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.hi) - (1 : Rat)) = N3.frac (1700135343513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29668773024838546361949 : Int) * (1700135343513 : Int) * (11084902850794854253994977525760000 : Int) = (50440929618193110100435739547186837 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.hi) - (1 : Rat))) = N3.frac (50440929618193110100435739547186837) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (844389558063 : Int) * (4330040176091739942966788096 : Int) = (1365130441894097698631015625 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082F03AtanValue.hi) = N3.frac (1365130441894097698631015625) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50440929618193110100435739547186837 : Int) * 4330040176091739942966788096 + (1365130441894097698631015625 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (53935663549442000208931139547186837 : Int) * 11084902850794854253994977525760000 * 4330040176091739942966788096 := rfl
  have hBridge77 : ((q11EdgeS002G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F03AtanValue.hi)) = N3.frac (53935663549442000208931139547186837) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385612856349356781749372190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5349879022181 : Int) * 1385612856349356781749372190720000 ≤ (6741957943676024083273812625103111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 839688110535572240993773091291136 rfl
  have hInt80 : (6741957943676024083273812625103111 : Int) * 1099511627776 < ((5349879022181 : Int)+1) * 1385612856349356781749372190720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545924745813784540755599099428863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F03AtanValue.lo))) = N3.frac (5349879022181) 1099511627776 := root129_rdn_cert (5349879022181 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5349879022185 : Int)-1) * 11084902850794854253994977525760000 < (53935663549442000208931139547186837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10634582681766195462042240010944511 rfl
  have hInt84 : (53935663549442000208931139547186837 : Int) * 1099511627776 ≤ (5349879022185 : Int) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 450320169028658791952737514815488 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F03AtanValue.hi))) = N3.frac (5349879022185) 1099511627776 := root129_rup_cert (5349879022185 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082F03.g.lo = N3.frac (5349879022181) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5349879022181 : Int) * 1099511627776 = (5349879022181 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F03AtanValue.lo))) = q11EdgeS002G037082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082F03.g.hi = N3.frac (5349879022185) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5349879022185 : Int) * 1099511627776 = (5349879022185 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F03AtanValue.hi))) = q11EdgeS002G037082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082F03.l.lo = N3.frac (487394824883) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (487394824883 : Int) * 274877906944 = (487394824883 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.lo) = q11EdgeS002G037082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082F03.l.hi = N3.frac (3899158599065) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3899158599065 : Int) * 2199023255552 = (3899158599065 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F03LogValue.hi) = q11EdgeS002G037082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082F03.a.lo = N3.frac (422194779031) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (422194779031 : Int) * 274877906944 = (422194779031 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G037082F03AtanValue.lo = q11EdgeS002G037082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082F03.a.hi = N3.frac (844389558063) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844389558063 : Int) * 549755813888 = (844389558063 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G037082F03AtanValue.hi = q11EdgeS002G037082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082F03_exact : edge (q11EdgeS002G037082X + frequencyEdge 3) q11EdgeS002G037082Y = q11EdgeS002G037082F03 := by
  rw [q11EdgeS002G037082F03U_exact]
  exact q11EdgeS002G037082F03AtU_exact

end Li2Lean.P0.Q11Data
end
