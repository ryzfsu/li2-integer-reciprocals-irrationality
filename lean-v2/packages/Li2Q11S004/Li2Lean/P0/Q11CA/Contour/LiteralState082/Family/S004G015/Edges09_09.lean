/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082F00U : Rat := ((14405868919307688549 : Rat) / 5495913327066005000)
def q11EdgeS004G015082F00LogArgument : Rat := ((223228092753951231408234945555185725401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082F00AtanArgument : Rat := ((4801956306435896183 : Rat) / 1320733526562500000)
theorem q11EdgeS004G015082F00U_exact : q11EdgeS004G015082X + frequencyEdge 0 = q11EdgeS004G015082F00U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 2 + (1 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (14405868919307688549 : Int) * 5495913327066005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G015082X + frequencyEdge 0) = N3.frac (14405868919307688549) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082F00U = N3.frac (14405868919307688549) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14405868919307688549 : Int) * 5495913327066005000 = (14405868919307688549 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X + frequencyEdge 0) = q11EdgeS004G015082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082F00LogArgument_exact : q11EdgeS004G015082F00U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082F00LogArgument := by
  have hBridge1 : q11EdgeS004G015082F00U = N3.frac (14405868919307688549) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14405868919307688549 : Int) * (14405868919307688549 : Int) * (30205063298621724447301626660025000000 : Int) = (207529059320275270370637289305185725401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082F00U * q11EdgeS004G015082F00U) = N3.frac (207529059320275270370637289305185725401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00U ^ 2) = (q11EdgeS004G015082F00U * q11EdgeS004G015082F00U) := pow_two q11EdgeS004G015082F00U
  have hBridge8 : (q11EdgeS004G015082F00U ^ 2) = N3.frac (207529059320275270370637289305185725401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((207529059320275270370637289305185725401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (223228092753951231408234945555185725401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082F00U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (223228092753951231408234945555185725401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082F00LogArgument = N3.frac (223228092753951231408234945555185725401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223228092753951231408234945555185725401 : Int) * 30205063298621724447301626660025000000 = (223228092753951231408234945555185725401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082F00U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082F00AtanArgument_exact : q11EdgeS004G015082F00U / q11EdgeS004G015082Y = q11EdgeS004G015082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G015082F00U = N3.frac (14405868919307688549) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14405868919307688549 : Int) * 1099182665413201 * (1320733526562500000 : Int) = (4801956306435896183 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082F00U / q11EdgeS004G015082Y) = N3.frac (4801956306435896183) (1320733526562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082F00AtanArgument = N3.frac (4801956306435896183) (1320733526562500000) := rfl
  have hInt10 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4801956306435896183 : Int) * 1320733526562500000 = (4801956306435896183 : Int) * 1320733526562500000 := rfl
  have hBridge13 : (q11EdgeS004G015082F00U / q11EdgeS004G015082Y) = q11EdgeS004G015082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082F00LogK : Int := 3
def q11EdgeS004G015082F00LogDown : Rat := ((507865769893 : Rat) / 549755813888)
def q11EdgeS004G015082F00LogUp : Rat := ((1015731539787 : Rat) / 1099511627776)
def q11EdgeS004G015082F00LogY : Rat := ((-41890043995 : Rat) / 1057621583781)
theorem q11EdgeS004G015082F00LogK_exact : logRed q11EdgeS004G015082F00LogArgument = q11EdgeS004G015082F00LogK := by
  have hBridge1 : q11EdgeS004G015082F00LogArgument = N3.frac (223228092753951231408234945555185725401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4368279558250912833602802835480434601 : Int) * 223228092753951231408234945555185725401 + (-32283419000446833307844698170011347157 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082F00LogArgument.num = (223228092753951231408234945555185725401 : Int) ∧ q11EdgeS004G015082F00LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (4368279558250912833602802835480434601) (-32283419000446833307844698170011347157) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 223228092753951231408234945555185725401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (223228092753951231408234945555185725401 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 223228092753951231408234945555185725401 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (241640506388973795578413013280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223228092753951231408234945555185725401 : Int) * 1 * (241640506388973795578413013280200000000 : Int) = (223228092753951231408234945555185725401 : Int) * 30205063298621724447301626660025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082F00LogArgument / pow2z (3 : Int)) = N3.frac (223228092753951231408234945555185725401) (241640506388973795578413013280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (241640506388973795578413013280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241640506388973795578413013280199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (223228092753951231408234945555185725401 : Int) * 3 ≤ (4 : Int) * 241640506388973795578413013280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296877747294041488088947216455242823797 rfl
  have hBridge42 : (q11EdgeS004G015082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (241640506388973795578413013280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241640506388973795578413013280199999999 rfl
  have hInt45 : (2 : Int) * 241640506388973795578413013280200000000 ≤ (223228092753951231408234945555185725401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186403265483906103067878810105157176203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 124 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G015082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 223228092753951231408234945555185725401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G015082F00LogDown_exact : rdn (q11EdgeS004G015082F00LogArgument / pow2z q11EdgeS004G015082F00LogK) = q11EdgeS004G015082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogArgument = N3.frac (223228092753951231408234945555185725401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241640506388973795578413013280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223228092753951231408234945555185725401 : Int) * 1 * (241640506388973795578413013280200000000 : Int) = (223228092753951231408234945555185725401 : Int) * 30205063298621724447301626660025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F00LogArgument / pow2z q11EdgeS004G015082F00LogK) = N3.frac (223228092753951231408234945555185725401) (241640506388973795578413013280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (241640506388973795578413013280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1015731539786 : Int) * 241640506388973795578413013280200000000 ≤ (223228092753951231408234945555185725401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87705066121813277071380307615660338176 rfl
  have hInt18 : (223228092753951231408234945555185725401 : Int) * 1099511627776 < ((1015731539786 : Int)+1) * 241640506388973795578413013280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153935440267160518507032705664539661823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082F00LogArgument / pow2z q11EdgeS004G015082F00LogK)) = N3.frac (1015731539786) 1099511627776 := root129_rdn_cert (1015731539786 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F00LogDown = N3.frac (507865769893) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1015731539786 : Int) * 549755813888 = (507865769893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082F00LogArgument / pow2z q11EdgeS004G015082F00LogK)) = q11EdgeS004G015082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F00LogUp_exact : rup (q11EdgeS004G015082F00LogArgument / pow2z q11EdgeS004G015082F00LogK) = q11EdgeS004G015082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogArgument = N3.frac (223228092753951231408234945555185725401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241640506388973795578413013280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223228092753951231408234945555185725401 : Int) * 1 * (241640506388973795578413013280200000000 : Int) = (223228092753951231408234945555185725401 : Int) * 30205063298621724447301626660025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F00LogArgument / pow2z q11EdgeS004G015082F00LogK) = N3.frac (223228092753951231408234945555185725401) (241640506388973795578413013280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (241640506388973795578413013280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1015731539787 : Int)-1) * 241640506388973795578413013280200000000 < (223228092753951231408234945555185725401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87705066121813277071380307615660338175 rfl
  have hInt18 : (223228092753951231408234945555185725401 : Int) * 1099511627776 ≤ (1015731539787 : Int) * 241640506388973795578413013280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153935440267160518507032705664539661824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082F00LogArgument / pow2z q11EdgeS004G015082F00LogK)) = N3.frac (1015731539787) 1099511627776 := root129_rup_cert (1015731539787 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F00LogUp = N3.frac (1015731539787) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1015731539787 : Int) * 1099511627776 = (1015731539787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082F00LogArgument / pow2z q11EdgeS004G015082F00LogK)) = q11EdgeS004G015082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F00LogY_exact : logCoordinate q11EdgeS004G015082F00LogDown = q11EdgeS004G015082F00LogY := by
  have hBridge1 : q11EdgeS004G015082F00LogDown = N3.frac (507865769893) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((507865769893 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-41890043995 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082F00LogDown - (1 : Rat)) = N3.frac (-41890043995) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((507865769893 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1057621583781 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082F00LogDown + (1 : Rat)) = N3.frac (1057621583781) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-41890043995 : Int) * 549755813888 * (1057621583781 : Int) = (-41890043995 : Int) * 549755813888 * (1057621583781 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082F00LogDown - (1 : Rat)) / (q11EdgeS004G015082F00LogDown + (1 : Rat))) = N3.frac (-41890043995) (1057621583781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082F00LogDown = ((q11EdgeS004G015082F00LogDown - (1 : Rat)) / (q11EdgeS004G015082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082F00LogDown = N3.frac (-41890043995) (1057621583781) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt23 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-41890043995 : Int) * 1057621583781 = (-41890043995 : Int) * 1057621583781 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082F00LogDown = q11EdgeS004G015082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082F00LogH0 : Rat := ((19271831765247232232500897230252480064444265778410272055293854505779995793865132818479735375006515374938144246747354651236 : Rat) / 19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811)
def q11EdgeS004G015082F00LogH1 : Rat := ((5745435121595975318801606279894063227727057200810129578907497019609068623759501178506762921700697 : Rat) / 17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851)
def q11EdgeS004G015082F00LogH2 : Rat := ((15412088306352870360725984653472755712124226881269655877503674857287859616 : Rat) / 76974082498397647064284724181288694769974409648988432586821851004013777455)
def q11EdgeS004G015082F00LogH3 : Rat := ((1968548553278856779164745233499189278019129101633 : Rat) / 13763025234330711967388498871908526169956560368731)
def q11EdgeS004G015082F00LogH4 : Rat := ((1368887837927429571650644 : Rat) / 12304197559273738824815571)
def q11EdgeS004G015082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F00LogP1 : Rat := ((1754775785903035560025 : Rat) / 1118563414479430802255961)
def q11EdgeS004G015082F00LogP2 : Rat := ((3079238058791616093267041211919665378000625 : Rat) / 1251184112211882906126227170173502379086960033521)
def q11EdgeS004G015082F00LogP3 : Rat := ((5403372384598595746352486370831887363298998194799022711675015625 : Rat) / 1399528772698139037532449530568885359454080175436153319760397290982068681)
def q11EdgeS004G015082F00LogP4 : Rat := ((9481707022710760168052957752714326631899932977236469462474153725006782465722500390625 : Rat) / 1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441)
def q11EdgeS004G015082F00LogP5 : Rat := ((16638269892479605613088447564042284214318658345456040837500311922908608962761875865978859522116328134765625 : Rat) / 1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801)
def q11EdgeS004G015082F00LogP6 : Rat := ((29196433126642714906400104039330096771226903116551892006412203043978177974304466812377012954680155817366057650765364843994140625 : Rat) / 1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761)
theorem q11EdgeS004G015082F00LogH6_exact : hsum (q11EdgeS004G015082F00LogY ^ 2) 6 0 = q11EdgeS004G015082F00LogH6 := by
  have hBridge1 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt2 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge6 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge8 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082F00LogH5_exact : hsum (q11EdgeS004G015082F00LogY ^ 2) 5 1 = q11EdgeS004G015082F00LogH5 := by
  have hBridge1 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt2 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge6 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge8 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1754775785903035560025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1118563414479430802255961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH6)) = q11EdgeS004G015082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 5 0 q11EdgeS004G015082F00LogH6 q11EdgeS004G015082F00LogH5 q11EdgeS004G015082F00LogH6_exact hBridge32
theorem q11EdgeS004G015082F00LogH4_exact : hsum (q11EdgeS004G015082F00LogY ^ 2) 4 2 = q11EdgeS004G015082F00LogH4 := by
  have hBridge1 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt2 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge6 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge8 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogH4 = N3.frac (1368887837927429571650644) (12304197559273738824815571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12304197559273738824815571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1754775785903035560025 : Int) * (1 : Int) * (12304197559273738824815571 : Int) = (1754775785903035560025 : Int) * 1118563414479430802255961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH5) = N3.frac (1754775785903035560025) (12304197559273738824815571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12304197559273738824815571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12304197559273738824815571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12304197559273738824815571 + (1754775785903035560025 : Int) * 9) * (12304197559273738824815571 : Int) = (1368887837927429571650644 : Int) * 9 * 12304197559273738824815571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH5)) = N3.frac (1368887837927429571650644) (12304197559273738824815571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12304197559273738824815571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12304197559273738824815571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1368887837927429571650644 : Int) * 12304197559273738824815571 = (1368887837927429571650644 : Int) * 12304197559273738824815571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH5)) = q11EdgeS004G015082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 4 1 q11EdgeS004G015082F00LogH5 q11EdgeS004G015082F00LogH4 q11EdgeS004G015082F00LogH5_exact hBridge32
theorem q11EdgeS004G015082F00LogH3_exact : hsum (q11EdgeS004G015082F00LogY ^ 2) 3 3 = q11EdgeS004G015082F00LogH3 := by
  have hBridge1 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt2 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge6 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge8 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogH3 = N3.frac (1968548553278856779164745233499189278019129101633) (13763025234330711967388498871908526169956560368731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F00LogH4 = N3.frac (1368887837927429571650644) (12304197559273738824815571) := rfl
  have hInt19 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12304197559273738824815571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13763025234330711967388498871908526169956560368731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1754775785903035560025 : Int) * (1368887837927429571650644 : Int) * (13763025234330711967388498871908526169956560368731 : Int) = (2402091231612212394959680369399825168191906100 : Int) * 1118563414479430802255961 * 12304197559273738824815571 := rfl
  have hBridge23 : ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH4) = N3.frac (2402091231612212394959680369399825168191906100) (13763025234330711967388498871908526169956560368731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13763025234330711967388498871908526169956560368731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13763025234330711967388498871908526169956560368731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13763025234330711967388498871908526169956560368731 + (2402091231612212394959680369399825168191906100 : Int) * 7) * (13763025234330711967388498871908526169956560368731 : Int) = (1968548553278856779164745233499189278019129101633 : Int) * 7 * 13763025234330711967388498871908526169956560368731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH4)) = N3.frac (1968548553278856779164745233499189278019129101633) (13763025234330711967388498871908526169956560368731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13763025234330711967388498871908526169956560368731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13763025234330711967388498871908526169956560368731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1968548553278856779164745233499189278019129101633 : Int) * 13763025234330711967388498871908526169956560368731 = (1968548553278856779164745233499189278019129101633 : Int) * 13763025234330711967388498871908526169956560368731 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH4)) = q11EdgeS004G015082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 3 2 q11EdgeS004G015082F00LogH4 q11EdgeS004G015082F00LogH3 q11EdgeS004G015082F00LogH4_exact hBridge32
theorem q11EdgeS004G015082F00LogH2_exact : hsum (q11EdgeS004G015082F00LogY ^ 2) 2 4 = q11EdgeS004G015082F00LogH2 := by
  have hBridge1 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt2 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge6 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge8 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogH2 = N3.frac (15412088306352870360725984653472755712124226881269655877503674857287859616) (76974082498397647064284724181288694769974409648988432586821851004013777455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F00LogH3 = N3.frac (1968548553278856779164745233499189278019129101633) (13763025234330711967388498871908526169956560368731) := rfl
  have hInt19 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13763025234330711967388498871908526169956560368731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15394816499679529412856944836257738953994881929797686517364370200802755491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1754775785903035560025 : Int) * (1968548553278856779164745233499189278019129101633 : Int) * (15394816499679529412856944836257738953994881929797686517364370200802755491 : Int) = (3454361334668189573807963443003351625868990294393872027860931297020825 : Int) * 1118563414479430802255961 * 13763025234330711967388498871908526169956560368731 := rfl
  have hBridge23 : ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH3) = N3.frac (3454361334668189573807963443003351625868990294393872027860931297020825) (15394816499679529412856944836257738953994881929797686517364370200802755491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15394816499679529412856944836257738953994881929797686517364370200802755491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76974082498397647064284724181288694769974409648988432586821851004013777455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15394816499679529412856944836257738953994881929797686517364370200802755491 + (3454361334668189573807963443003351625868990294393872027860931297020825 : Int) * 5) * (76974082498397647064284724181288694769974409648988432586821851004013777455 : Int) = (15412088306352870360725984653472755712124226881269655877503674857287859616 : Int) * 5 * 15394816499679529412856944836257738953994881929797686517364370200802755491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH3)) = N3.frac (15412088306352870360725984653472755712124226881269655877503674857287859616) (76974082498397647064284724181288694769974409648988432586821851004013777455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76974082498397647064284724181288694769974409648988432586821851004013777455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76974082498397647064284724181288694769974409648988432586821851004013777455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15412088306352870360725984653472755712124226881269655877503674857287859616 : Int) * 76974082498397647064284724181288694769974409648988432586821851004013777455 = (15412088306352870360725984653472755712124226881269655877503674857287859616 : Int) * 76974082498397647064284724181288694769974409648988432586821851004013777455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH3)) = q11EdgeS004G015082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 2 3 q11EdgeS004G015082F00LogH3 q11EdgeS004G015082F00LogH2 q11EdgeS004G015082F00LogH3_exact hBridge32
theorem q11EdgeS004G015082F00LogH1_exact : hsum (q11EdgeS004G015082F00LogY ^ 2) 1 5 = q11EdgeS004G015082F00LogH1 := by
  have hBridge1 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt2 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge6 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge8 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogH1 = N3.frac (5745435121595975318801606279894063227727057200810129578907497019609068623759501178506762921700697) (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F00LogH2 = N3.frac (15412088306352870360725984653472755712124226881269655877503674857287859616) (76974082498397647064284724181288694769974409648988432586821851004013777455) := rfl
  have hInt19 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76974082498397647064284724181288694769974409648988432586821851004013777455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1754775785903035560025 : Int) * (15412088306352870360725984653472755712124226881269655877503674857287859616 : Int) * (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 : Int) = (5408951874037468473825658188332004239594869951735236218644775553292526130476530564193628290080 : Int) * 1118563414479430802255961 * 76974082498397647064284724181288694769974409648988432586821851004013777455 := rfl
  have hBridge23 : ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH2) = N3.frac (5408951874037468473825658188332004239594869951735236218644775553292526130476530564193628290080) (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 + (5408951874037468473825658188332004239594869951735236218644775553292526130476530564193628290080 : Int) * 3) * (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 : Int) = (5745435121595975318801606279894063227727057200810129578907497019609068623759501178506762921700697 : Int) * 3 * 17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH2)) = N3.frac (5745435121595975318801606279894063227727057200810129578907497019609068623759501178506762921700697) (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5745435121595975318801606279894063227727057200810129578907497019609068623759501178506762921700697 : Int) * 17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 = (5745435121595975318801606279894063227727057200810129578907497019609068623759501178506762921700697 : Int) * 17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH2)) = q11EdgeS004G015082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 1 4 q11EdgeS004G015082F00LogH2 q11EdgeS004G015082F00LogH1 q11EdgeS004G015082F00LogH2_exact hBridge32
theorem q11EdgeS004G015082F00LogH0_exact : hsum (q11EdgeS004G015082F00LogY ^ 2) 0 6 = q11EdgeS004G015082F00LogH0 := by
  have hBridge1 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt2 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge6 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge8 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F00LogH0 = N3.frac (19271831765247232232500897230252480064444265778410272055293854505779995793865132818479735375006515374938144246747354651236) (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F00LogH1 = N3.frac (5745435121595975318801606279894063227727057200810129578907497019609068623759501178506762921700697) (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851) := rfl
  have hInt19 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1754775785903035560025 : Int) * (5745435121595975318801606279894063227727057200810129578907497019609068623759501178506762921700697 : Int) * (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 : Int) = (10081950430853480265508439462862120956108072849814759974957906772951212786150142022947947201383736261470039140827837425 : Int) * 1118563414479430802255961 * 17220078509165813550983341865117193670462386992575183028066556732167328292887073943827707880231851 := rfl
  have hBridge23 : ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH1) = N3.frac (10081950430853480265508439462862120956108072849814759974957906772951212786150142022947947201383736261470039140827837425) (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 + (10081950430853480265508439462862120956108072849814759974957906772951212786150142022947947201383736261470039140827837425 : Int) * 1) * (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 : Int) = (19271831765247232232500897230252480064444265778410272055293854505779995793865132818479735375006515374938144246747354651236 : Int) * 1 * 19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH1)) = N3.frac (19271831765247232232500897230252480064444265778410272055293854505779995793865132818479735375006515374938144246747354651236) (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19271831765247232232500897230252480064444265778410272055293854505779995793865132818479735375006515374938144246747354651236 : Int) * 19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 = (19271831765247232232500897230252480064444265778410272055293854505779995793865132818479735375006515374938144246747354651236 : Int) * 19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F00LogY ^ 2) * q11EdgeS004G015082F00LogH1)) = q11EdgeS004G015082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 0 5 q11EdgeS004G015082F00LogH1 q11EdgeS004G015082F00LogH0 q11EdgeS004G015082F00LogH1_exact hBridge32
theorem q11EdgeS004G015082F00LogP0_exact : (q11EdgeS004G015082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F00LogP0 := by
  have hBridge1 : q11EdgeS004G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082F00LogP1_exact : (q11EdgeS004G015082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F00LogP1 := by
  have hBridge1 : q11EdgeS004G015082F00LogP1 = N3.frac (1754775785903035560025) (1118563414479430802255961) := rfl
  have hBridge2 : q11EdgeS004G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt4 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge8 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge10 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1754775785903035560025 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1 * 1118563414479430802255961 := rfl
  have hBridge15 : (q11EdgeS004G015082F00LogP0 * (q11EdgeS004G015082F00LogY ^ 2)) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1754775785903035560025 : Int) * 1118563414479430802255961 = (1754775785903035560025 : Int) * 1118563414479430802255961 := rfl
  have hBridge19 : (q11EdgeS004G015082F00LogP0 * (q11EdgeS004G015082F00LogY ^ 2)) = q11EdgeS004G015082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 0 q11EdgeS004G015082F00LogP0 q11EdgeS004G015082F00LogP1 q11EdgeS004G015082F00LogP0_exact hBridge19
theorem q11EdgeS004G015082F00LogP2_exact : (q11EdgeS004G015082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F00LogP2 := by
  have hBridge1 : q11EdgeS004G015082F00LogP2 = N3.frac (3079238058791616093267041211919665378000625) (1251184112211882906126227170173502379086960033521) := rfl
  have hBridge2 : q11EdgeS004G015082F00LogP1 = N3.frac (1754775785903035560025) (1118563414479430802255961) := rfl
  have hBridge3 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt4 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge8 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge10 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge9.trans hBridge8
  have hInt11 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1251184112211882906126227170173502379086960033521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1754775785903035560025 : Int) * (1754775785903035560025 : Int) * (1251184112211882906126227170173502379086960033521 : Int) = (3079238058791616093267041211919665378000625 : Int) * 1118563414479430802255961 * 1118563414479430802255961 := rfl
  have hBridge15 : (q11EdgeS004G015082F00LogP1 * (q11EdgeS004G015082F00LogY ^ 2)) = N3.frac (3079238058791616093267041211919665378000625) (1251184112211882906126227170173502379086960033521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1251184112211882906126227170173502379086960033521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1251184112211882906126227170173502379086960033521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3079238058791616093267041211919665378000625 : Int) * 1251184112211882906126227170173502379086960033521 = (3079238058791616093267041211919665378000625 : Int) * 1251184112211882906126227170173502379086960033521 := rfl
  have hBridge19 : (q11EdgeS004G015082F00LogP1 * (q11EdgeS004G015082F00LogY ^ 2)) = q11EdgeS004G015082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 1 q11EdgeS004G015082F00LogP1 q11EdgeS004G015082F00LogP2 q11EdgeS004G015082F00LogP1_exact hBridge19
theorem q11EdgeS004G015082F00LogP3_exact : (q11EdgeS004G015082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F00LogP3 := by
  have hBridge1 : q11EdgeS004G015082F00LogP3 = N3.frac (5403372384598595746352486370831887363298998194799022711675015625) (1399528772698139037532449530568885359454080175436153319760397290982068681) := rfl
  have hBridge2 : q11EdgeS004G015082F00LogP2 = N3.frac (3079238058791616093267041211919665378000625) (1251184112211882906126227170173502379086960033521) := rfl
  have hBridge3 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt4 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge8 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge10 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge9.trans hBridge8
  have hInt11 : (1251184112211882906126227170173502379086960033521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1399528772698139037532449530568885359454080175436153319760397290982068681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3079238058791616093267041211919665378000625 : Int) * (1754775785903035560025 : Int) * (1399528772698139037532449530568885359454080175436153319760397290982068681 : Int) = (5403372384598595746352486370831887363298998194799022711675015625 : Int) * 1251184112211882906126227170173502379086960033521 * 1118563414479430802255961 := rfl
  have hBridge15 : (q11EdgeS004G015082F00LogP2 * (q11EdgeS004G015082F00LogY ^ 2)) = N3.frac (5403372384598595746352486370831887363298998194799022711675015625) (1399528772698139037532449530568885359454080175436153319760397290982068681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1399528772698139037532449530568885359454080175436153319760397290982068681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1399528772698139037532449530568885359454080175436153319760397290982068681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5403372384598595746352486370831887363298998194799022711675015625 : Int) * 1399528772698139037532449530568885359454080175436153319760397290982068681 = (5403372384598595746352486370831887363298998194799022711675015625 : Int) * 1399528772698139037532449530568885359454080175436153319760397290982068681 := rfl
  have hBridge19 : (q11EdgeS004G015082F00LogP2 * (q11EdgeS004G015082F00LogY ^ 2)) = q11EdgeS004G015082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 2 q11EdgeS004G015082F00LogP2 q11EdgeS004G015082F00LogP3 q11EdgeS004G015082F00LogP2_exact hBridge19
theorem q11EdgeS004G015082F00LogP4_exact : (q11EdgeS004G015082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F00LogP4 := by
  have hBridge1 : q11EdgeS004G015082F00LogP4 = N3.frac (9481707022710760168052957752714326631899932977236469462474153725006782465722500390625) (1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441) := rfl
  have hBridge2 : q11EdgeS004G015082F00LogP3 = N3.frac (5403372384598595746352486370831887363298998194799022711675015625) (1399528772698139037532449530568885359454080175436153319760397290982068681) := rfl
  have hBridge3 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt4 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge8 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge10 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge9.trans hBridge8
  have hInt11 : (1399528772698139037532449530568885359454080175436153319760397290982068681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5403372384598595746352486370831887363298998194799022711675015625 : Int) * (1754775785903035560025 : Int) * (1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441 : Int) = (9481707022710760168052957752714326631899932977236469462474153725006782465722500390625 : Int) * 1399528772698139037532449530568885359454080175436153319760397290982068681 * 1118563414479430802255961 := rfl
  have hBridge15 : (q11EdgeS004G015082F00LogP3 * (q11EdgeS004G015082F00LogY ^ 2)) = N3.frac (9481707022710760168052957752714326631899932977236469462474153725006782465722500390625) (1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9481707022710760168052957752714326631899932977236469462474153725006782465722500390625 : Int) * 1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441 = (9481707022710760168052957752714326631899932977236469462474153725006782465722500390625 : Int) * 1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441 := rfl
  have hBridge19 : (q11EdgeS004G015082F00LogP3 * (q11EdgeS004G015082F00LogY ^ 2)) = q11EdgeS004G015082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 3 q11EdgeS004G015082F00LogP3 q11EdgeS004G015082F00LogP4 q11EdgeS004G015082F00LogP3_exact hBridge19
theorem q11EdgeS004G015082F00LogP5_exact : (q11EdgeS004G015082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F00LogP5 := by
  have hBridge1 : q11EdgeS004G015082F00LogP5 = N3.frac (16638269892479605613088447564042284214318658345456040837500311922908608962761875865978859522116328134765625) (1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801) := rfl
  have hBridge2 : q11EdgeS004G015082F00LogP4 = N3.frac (9481707022710760168052957752714326631899932977236469462474153725006782465722500390625) (1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441) := rfl
  have hBridge3 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt4 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge8 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge10 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge9.trans hBridge8
  have hInt11 : (1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9481707022710760168052957752714326631899932977236469462474153725006782465722500390625 : Int) * (1754775785903035560025 : Int) * (1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801 : Int) = (16638269892479605613088447564042284214318658345456040837500311922908608962761875865978859522116328134765625 : Int) * 1565461682651437595543940169556108515496580635688653002551505157469757117535188540347973443657441 * 1118563414479430802255961 := rfl
  have hBridge15 : (q11EdgeS004G015082F00LogP4 * (q11EdgeS004G015082F00LogY ^ 2)) = N3.frac (16638269892479605613088447564042284214318658345456040837500311922908608962761875865978859522116328134765625) (1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16638269892479605613088447564042284214318658345456040837500311922908608962761875865978859522116328134765625 : Int) * 1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801 = (16638269892479605613088447564042284214318658345456040837500311922908608962761875865978859522116328134765625 : Int) * 1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801 := rfl
  have hBridge19 : (q11EdgeS004G015082F00LogP4 * (q11EdgeS004G015082F00LogY ^ 2)) = q11EdgeS004G015082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 4 q11EdgeS004G015082F00LogP4 q11EdgeS004G015082F00LogP5 q11EdgeS004G015082F00LogP4_exact hBridge19
theorem q11EdgeS004G015082F00LogP6_exact : (q11EdgeS004G015082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F00LogP6 := by
  have hBridge1 : q11EdgeS004G015082F00LogP6 = N3.frac (29196433126642714906400104039330096771226903116551892006412203043978177974304466812377012954680155817366057650765364843994140625) (1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761) := rfl
  have hBridge2 : q11EdgeS004G015082F00LogP5 = N3.frac (16638269892479605613088447564042284214318658345456040837500311922908608962761875865978859522116328134765625) (1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801) := rfl
  have hBridge3 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hInt4 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge8 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge10 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge9.trans hBridge8
  have hInt11 : (1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16638269892479605613088447564042284214318658345456040837500311922908608962761875865978859522116328134765625 : Int) * (1754775785903035560025 : Int) * (1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761 : Int) = (29196433126642714906400104039330096771226903116551892006412203043978177974304466812377012954680155817366057650765364843994140625 : Int) * 1751068164983307159294126253708147085771650700505496117756263327182458598279907516041526129800466512606970382509684255801 * 1118563414479430802255961 := rfl
  have hBridge15 : (q11EdgeS004G015082F00LogP5 * (q11EdgeS004G015082F00LogY ^ 2)) = N3.frac (29196433126642714906400104039330096771226903116551892006412203043978177974304466812377012954680155817366057650765364843994140625) (1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29196433126642714906400104039330096771226903116551892006412203043978177974304466812377012954680155817366057650765364843994140625 : Int) * 1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761 = (29196433126642714906400104039330096771226903116551892006412203043978177974304466812377012954680155817366057650765364843994140625 : Int) * 1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761 := rfl
  have hBridge19 : (q11EdgeS004G015082F00LogP5 * (q11EdgeS004G015082F00LogY ^ 2)) = q11EdgeS004G015082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00LogY ^ 2) 5 q11EdgeS004G015082F00LogP5 q11EdgeS004G015082F00LogP6 q11EdgeS004G015082F00LogP5_exact hBridge19
def q11EdgeS004G015082F00LogPositive : QI := ⟨((2199226134091 : Rat) / 1099511627776), ((1099613067047 : Rat) / 549755813888)⟩
theorem q11EdgeS004G015082F00LogPositive_exact : logPos q11EdgeS004G015082F00LogArgument q11EdgeS004G015082F00LogK = q11EdgeS004G015082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082F00LogArgument q11EdgeS004G015082F00LogK q11EdgeS004G015082F00LogDown q11EdgeS004G015082F00LogUp q11EdgeS004G015082F00LogY q11EdgeS004G015082F00LogH0 q11EdgeS004G015082F00LogP6 q11EdgeS004G015082F00LogPositive
    q11EdgeS004G015082F00LogDown_exact q11EdgeS004G015082F00LogUp_exact q11EdgeS004G015082F00LogY_exact q11EdgeS004G015082F00LogH0_exact q11EdgeS004G015082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F00LogDown = N3.frac (507865769893) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G015082F00LogUp = N3.frac (1015731539787) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082F00LogY = N3.frac (-41890043995) (1057621583781) := rfl
  have hBridge7 : q11EdgeS004G015082F00LogH0 = N3.frac (19271831765247232232500897230252480064444265778410272055293854505779995793865132818479735375006515374938144246747354651236) (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811) := rfl
  have hBridge8 : q11EdgeS004G015082F00LogP6 = N3.frac (29196433126642714906400104039330096771226903116551892006412203043978177974304466812377012954680155817366057650765364843994140625) (1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (507865769893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507865769892 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1057621583781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057621583780 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-41890043995 : Int) * 1 < (0 : Int) * 1057621583781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41890043994 rfl
  have hBridge16 : q11EdgeS004G015082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082F00LogY) = N3.frac (41890043995) (1057621583781) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-41890043995) (1057621583781))
  have hInt18 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-41890043995 : Int) * (19271831765247232232500897230252480064444265778410272055293854505779995793865132818479735375006515374938144246747354651236 : Int) * (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 : Int) = (-807297880510445070271444653852250034857430728683079217556178637900253005595925364862634463874980752467802782899902821990143921127820 : Int) * 1057621583781 * 19261749814816378752235388790789617943488157705560457295318896599007044581078982676456787427805131638676674207606526813811 := rfl
  have hBridge22 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0) = N3.frac (-807297880510445070271444653852250034857430728683079217556178637900253005595925364862634463874980752467802782899902821990143921127820) (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-807297880510445070271444653852250034857430728683079217556178637900253005595925364862634463874980752467802782899902821990143921127820 : Int) * (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 : Int) = (-1614595761020890140542889307704500069714861457366158435112357275800506011191850729725268927749961504935605565799805643980287842255640 : Int) * 1 * 20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) = N3.frac (-1614595761020890140542889307704500069714861457366158435112357275800506011191850729725268927749961504935605565799805643980287842255640) (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2071543074598218494643975321458019852560942471257064230416401323424152526916214572982740629466016411588015567583076090295141004921853861591493986889124956341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41890043995 : Int) * (29196433126642714906400104039330096771226903116551892006412203043978177974304466812377012954680155817366057650765364843994140625 : Int) * (2071543074598218494643975321458019852560942471257064230416401323424152526916214572982740629466016411588015567583076090295141004921853861591493986889124956341 : Int) = (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875 : Int) * 1057621583781 * 1958680785609959324253500119064832151379524713263775583669601221232068949876913322341750399695757106562025661080078439541073306217007874201079761 := rfl
  have hBridge32 : ((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) = N3.frac (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875) (2071543074598218494643975321458019852560942471257064230416401323424152526916214572982740629466016411588015567583076090295141004921853861591493986889124956341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1057621583781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-41890043995 : Int) * (-41890043995 : Int) * (1118563414479430802255961 : Int) = (1754775785903035560025 : Int) * 1057621583781 * 1057621583781 := rfl
  have hBridge37 : (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) = N3.frac (1754775785903035560025) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082F00LogY ^ 2) = (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogY) := pow_two q11EdgeS004G015082F00LogY
  have hBridge39 : (q11EdgeS004G015082F00LogY ^ 2) = N3.frac (1754775785903035560025) (1118563414479430802255961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1118563414479430802255961 - (1754775785903035560025 : Int) * 1) * (1118563414479430802255961 : Int) = (1116808638693527766695936 : Int) * 1 * 1118563414479430802255961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2)) = N3.frac (1116808638693527766695936) (1118563414479430802255961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2071543074598218494643975321458019852560942471257064230416401323424152526916214572982740629466016411588015567583076090295141004921853861591493986889124956341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1118563414479430802255961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2068293286897579439812036060658838760522604287768229495580171897793875576880833332511593808737043272936459974705119823210172404354517557934780523384265506816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1116808638693527766695936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875 : Int) * 1118563414479430802255961 * (2068293286897579439812036060658838760522604287768229495580171897793875576880833332511593808737043272936459974705119823210172404354517557934780523384265506816 : Int) = (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875 : Int) * 2071543074598218494643975321458019852560942471257064230416401323424152526916214572982740629466016411588015567583076090295141004921853861591493986889124956341 * (1116808638693527766695936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))) = N3.frac (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875) (2068293286897579439812036060658838760522604287768229495580171897793875576880833332511593808737043272936459974705119823210172404354517557934780523384265506816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2068293286897579439812036060658838760522604287768229495580171897793875576880833332511593808737043272936459974705119823210172404354517557934780523384265506816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875 : Int) * (1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408 : Int) = (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875 : Int) * 1 * 2068293286897579439812036060658838760522604287768229495580171897793875576880833332511593808737043272936459974705119823210172404354517557934780523384265506816 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2)))) = N3.frac (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875) (1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G015082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G015082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G015082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1015731539787 : Int) * 549755813888 - (507865769893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G015082F00LogUp - q11EdgeS004G015082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1015731539786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (507865769893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1015731539786 : Int) = (1 : Int) * 1099511627776 * (507865769893 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082F00LogUp - q11EdgeS004G015082F00LogDown) / q11EdgeS004G015082F00LogDown) = N3.frac (1) (1015731539786) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11375613077936686918966198333623613182874323582725262225690945437866315672844583328813765948053738001150529860878159027655948223949846568641292878613460287488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1614595761020890140542889307704500069714861457366158435112357275800506011191850729725268927749961504935605565799805643980287842255640 : Int) * 1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408 - (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875 : Int) * 20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391) * (11375613077936686918966198333623613182874323582725262225690945437866315672844583328813765948053738001150529860878159027655948223949846568641292878613460287488 : Int) = (-901597246953040413285876511076624014296571421732577381444217154907203764964110003221676692189496185017042762806946368633867225363829302180499490282265305145 : Int) * 20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 * 1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) = N3.frac (-901597246953040413285876511076624014296571421732577381444217154907203764964110003221676692189496185017042762806946368633867225363829302180499490282265305145) (11375613077936686918966198333623613182874323582725262225690945437866315672844583328813765948053738001150529860878159027655948223949846568641292878613460287488) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11375613077936686918966198333623613182874323582725262225690945437866315672844583328813765948053738001150529860878159027655948223949846568641292878613460287488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5424315012901633700831507841884428588330423156130438912244293898518712841436664261252291654612416267943634920538978113010381805396006855316778601938944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-901597246953040413285876511076624014296571421732577381444217154907203764964110003221676692189496185017042762806946368633867225363829302180499490282265305145 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 11375613077936686918966198333623613182874323582725262225690945437866315672844583328813765948053738001150529860878159027655948223949846568641292878613460287488) * (5424315012901633700831507841884428588330423156130438912244293898518712841436664261252291654612416267943634920538978113010381805396006855316778601938944000000000000000000000 : Int) = (10849630903904403405278701705011486510333588252589325556712828087647646713908158573075970370219288274244233534291540158762300729675831744536901293332726969905990304649128819 : Int) * 11375613077936686918966198333623613182874323582725262225690945437866315672844583328813765948053738001150529860878159027655948223949846568641292878613460287488 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) + ((q11EdgeS004G015082F00LogK : Rat) * L2.lo)) = N3.frac (10849630903904403405278701705011486510333588252589325556712828087647646713908158573075970370219288274244233534291540158762300729675831744536901293332726969905990304649128819) (5424315012901633700831507841884428588330423156130438912244293898518712841436664261252291654612416267943634920538978113010381805396006855316778601938944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1614595761020890140542889307704500069714861457366158435112357275800506011191850729725268927749961504935605565799805643980287842255640 : Int) * 1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408 + (1223039868172138734075342665280114964074302421679961368849096007617118795163554094295490483198236668342919340010267478737140862303466796875 : Int) * 20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391) * (3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496 : Int) = (-300532415651013462126333137096523954879677595190016057269854625982684550094665945215021066197102036838750710815246555029880581712648256654466839868665257965 : Int) * 20371642345539481955638348487031210194963841508172749914921787058499204961816827324126489820802512520336416010430568086095433524399391 * 1034146643448789719906018030329419380261302143884114747790085948896937788440416666255796904368521636468229987352559911605086202177258778967390261692132753408 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) = N3.frac (-300532415651013462126333137096523954879677595190016057269854625982684550094665945215021066197102036838750710815246555029880581712648256654466839868665257965) (3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1015731539786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-300532415651013462126333137096523954879677595190016057269854625982684550094665945215021066197102036838750710815246555029880581712648256654466839868665257965 : Int) * 1015731539786 + (1 : Int) * 3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496) * (3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496 : Int) = (-300532415647280319187030702686870671485320256398819407320835776804957580161263059917826220240852331642052099967268936184754178094153058816718044033473077229 : Int) * 3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496 * 1015731539786 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) + ((q11EdgeS004G015082F00LogUp - q11EdgeS004G015082F00LogDown) / q11EdgeS004G015082F00LogDown)) = N3.frac (-300532415647280319187030702686870671485320256398819407320835776804957580161263059917826220240852331642052099967268936184754178094153058816718044033473077229) (3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1808105004300544566943835947294809529443474385376812970748097966172904280478888087084097218204138755981211640179659371003460601798668951772259533979648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-300532415647280319187030702686870671485320256398819407320835776804957580161263059917826220240852331642052099967268936184754178094153058816718044033473077229 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496) * (1808105004300544566943835947294809529443474385376812970748097966172904280478888087084097218204138755981211640179659371003460601798668951772259533979648000000000000000000000 : Int) = (3616543634636581240645400854797056677932201150040817144543608609025787419084440267503295642905488615510490831638315963921822354079108953083732100163938306737933358830033967 : Int) * 3791871025978895639655399444541204394291441194241754075230315145955438557614861109604588649351246000383509953626053009218649407983282189547097626204486762496 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) + ((q11EdgeS004G015082F00LogUp - q11EdgeS004G015082F00LogDown) / q11EdgeS004G015082F00LogDown)) + ((q11EdgeS004G015082F00LogK : Rat) * L2.hi)) = N3.frac (3616543634636581240645400854797056677932201150040817144543608609025787419084440267503295642905488615510490831638315963921822354079108953083732100163938306737933358830033967) (1808105004300544566943835947294809529443474385376812970748097966172904280478888087084097218204138755981211640179659371003460601798668951772259533979648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5424315012901633700831507841884428588330423156130438912244293898518712841436664261252291654612416267943634920538978113010381805396006855316778601938944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2199226134091 : Int) * 5424315012901633700831507841884428588330423156130438912244293898518712841436664261252291654612416267943634920538978113010381805396006855316778601938944000000000000000000000 ≤ (10849630903904403405278701705011486510333588252589325556712828087647646713908158573075970370219288274244233534291540158762300729675831744536901293332726969905990304649128819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5292149694304499347283737029872430592548713797265339416589323450823793548909807082868966568348872883172025351326656719761070495609162421370716715371661558037768319002476544 rfl
  have hInt115 : (10849630903904403405278701705011486510333588252589325556712828087647646713908158573075970370219288274244233534291540158762300729675831744536901293332726969905990304649128819 : Int) * 1099511627776 < ((2199226134091 : Int)+1) * 5424315012901633700831507841884428588330423156130438912244293898518712841436664261252291654612416267943634920538978113010381805396006855316778601938944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132165318597134353547770812011997995781709358865099495654970447694919292526857178383325086263543384771609569212321393249311309786844433946061886567282441962231680997523455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) + ((q11EdgeS004G015082F00LogK : Rat) * L2.lo))) = N3.frac (2199226134091) 1099511627776 := root129_rdn_cert (2199226134091 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1808105004300544566943835947294809529443474385376812970748097966172904280478888087084097218204138755981211640179659371003460601798668951772259533979648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2199226134094 : Int)-1) * 1808105004300544566943835947294809529443474385376812970748097966172904280478888087084097218204138755981211640179659371003460601798668951772259533979648000000000000000000000 < (3616543634636581240645400854797056677932201150040817144543608609025787419084440267503295642905488615510490831638315963921822354079108953083732100163938306737933358830033967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105086643143096440765143284216833929520426698873194047718523553957991655238417605518673355462019125004719917568703923503317361534500402831841715327032013421749973540667391 rfl
  have hInt119 : (3616543634636581240645400854797056677932201150040817144543608609025787419084440267503295642905488615510490831638315963921822354079108953083732100163938306737933358830033967 : Int) * 1099511627776 ≤ (2199226134094 : Int) * 1808105004300544566943835947294809529443474385376812970748097966172904280478888087084097218204138755981211640179659371003460601798668951772259533979648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1703018361157448126178692663077975599923047686503618923029574412214912625240470481565423862742119630976491722610955447500143240264168548940417818652615986578250026459332608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) + ((q11EdgeS004G015082F00LogUp - q11EdgeS004G015082F00LogDown) / q11EdgeS004G015082F00LogDown)) + ((q11EdgeS004G015082F00LogK : Rat) * L2.hi))) = N3.frac (2199226134094) 1099511627776 := root129_rup_cert (2199226134094 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082F00LogPositive.lo = N3.frac (2199226134091) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G015082F00LogPositive.hi = N3.frac (1099613067047) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2199226134091 : Int) * 1099511627776 = (2199226134091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) + ((q11EdgeS004G015082F00LogK : Rat) * L2.lo))) = q11EdgeS004G015082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2199226134094 : Int) * 549755813888 = (1099613067047 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082F00LogY * q11EdgeS004G015082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F00LogY) * q11EdgeS004G015082F00LogP6) / ((1 : Rat) - (q11EdgeS004G015082F00LogY ^ 2))))) + ((q11EdgeS004G015082F00LogUp - q11EdgeS004G015082F00LogDown) / q11EdgeS004G015082F00LogDown)) + ((q11EdgeS004G015082F00LogK : Rat) * L2.hi))) = q11EdgeS004G015082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082F00LogValue : QI := ⟨((2199226134091 : Rat) / 1099511627776), ((1099613067047 : Rat) / 549755813888)⟩
theorem q11EdgeS004G015082F00LogValue_exact : logI q11EdgeS004G015082F00LogArgument = q11EdgeS004G015082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082F00LogArgument q11EdgeS004G015082F00LogK q11EdgeS004G015082F00LogPositive q11EdgeS004G015082F00LogValue q11EdgeS004G015082F00LogK_exact q11EdgeS004G015082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F00LogArgument = N3.frac (223228092753951231408234945555185725401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (223228092753951231408234945555185725401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223228092753951231408234945555185725400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F00LogPositive.lo = N3.frac (2199226134091) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G015082F00LogPositive.hi = N3.frac (1099613067047) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G015082F00LogValue.lo = N3.frac (2199226134091) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G015082F00LogValue.hi = N3.frac (1099613067047) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2199226134091 : Int) * 1099511627776 = (2199226134091 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G015082F00LogPositive.lo = q11EdgeS004G015082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1099613067047 : Int) * 549755813888 = (1099613067047 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G015082F00LogPositive.hi = q11EdgeS004G015082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082F00AtanMagnitude : Rat := ((4801956306435896183 : Rat) / 1320733526562500000)
def q11EdgeS004G015082F00AtanReduced : Rat := ((1320733526562500000 : Rat) / 4801956306435896183)
def q11EdgeS004G015082F00AtanRatio : Rat := ((480977799814103817 : Rat) / 20528558752306084732)
def q11EdgeS004G015082F00AtanDown : Rat := ((25761218309 : Rat) / 1099511627776)
def q11EdgeS004G015082F00AtanUp : Rat := ((12880609155 : Rat) / 549755813888)
def q11EdgeS004G015082F00AtanIndex : Nat := 1
theorem q11EdgeS004G015082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082F00AtanArgument = q11EdgeS004G015082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082F00AtanArgument = N3.frac (4801956306435896183) (1320733526562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt5 : (0 : Int) * 1320733526562500000 ≤ (4801956306435896183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4801956306435896183 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082F00AtanMagnitude = N3.frac (4801956306435896183) (1320733526562500000) := rfl
  have hInt8 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4801956306435896183 : Int) * 1320733526562500000 = (4801956306435896183 : Int) * 1320733526562500000 := rfl
  have hBridge11 : q11EdgeS004G015082F00AtanArgument = q11EdgeS004G015082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082F00AtanMagnitude = q11EdgeS004G015082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G015082F00AtanMagnitude = N3.frac (4801956306435896183) (1320733526562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt5 : (1 : Int) * 1320733526562500000 < (4801956306435896183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3481222779873396182 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1320733526562500000 * (4801956306435896183 : Int) = (1320733526562500000 : Int) * 1 * (4801956306435896183 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082F00AtanMagnitude) = N3.frac (1320733526562500000) (4801956306435896183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082F00AtanReduced = N3.frac (1320733526562500000) (4801956306435896183) := rfl
  have hInt14 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1320733526562500000 : Int) * 4801956306435896183 = (1320733526562500000 : Int) * 4801956306435896183 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082F00AtanMagnitude) = q11EdgeS004G015082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082F00AtanIndex_exact : atIdx q11EdgeS004G015082F00AtanReduced = q11EdgeS004G015082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G015082F00AtanReduced = N3.frac (1320733526562500000) (4801956306435896183) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4801956306435896183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4801956306435896182 rfl
  have hInt12 : (1 : Int) * 4801956306435896183 ≤ (1320733526562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5763911906064103817 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4801956306435896183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4801956306435896182 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1320733526562500000 : Int) * 8 < (3 : Int) * 4801956306435896183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3840000706807688548 rfl
  have hBridge25 : q11EdgeS004G015082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G015082F00AtanIndex]
theorem q11EdgeS004G015082F00AtanRatio_exact : (q11EdgeS004G015082F00AtanReduced - (q11EdgeS004G015082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082F00AtanReduced * ((q11EdgeS004G015082F00AtanIndex : Rat) / 4)) = q11EdgeS004G015082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G015082F00AtanReduced = N3.frac (1320733526562500000) (4801956306435896183) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G015082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G015082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19207825225743584732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1320733526562500000 : Int) * 4 - (1 : Int) * 4801956306435896183) * (19207825225743584732 : Int) = (480977799814103817 : Int) * 4801956306435896183 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082F00AtanReduced - ((q11EdgeS004G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (480977799814103817) (19207825225743584732) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1320733526562500000 : Int) * (1 : Int) * (4801956306435896183 : Int) = (330183381640625000 : Int) * 4801956306435896183 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082F00AtanReduced * ((q11EdgeS004G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (330183381640625000) (4801956306435896183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4801956306435896183 + (330183381640625000 : Int) * 1) * (4801956306435896183 : Int) = (5132139688076521183 : Int) * 1 * 4801956306435896183 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082F00AtanReduced * ((q11EdgeS004G015082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5132139688076521183) (4801956306435896183) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19207825225743584732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4801956306435896183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20528558752306084732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5132139688076521183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (480977799814103817 : Int) * 4801956306435896183 * (20528558752306084732 : Int) = (480977799814103817 : Int) * 19207825225743584732 * (5132139688076521183 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082F00AtanReduced - ((q11EdgeS004G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F00AtanReduced * ((q11EdgeS004G015082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (480977799814103817) (20528558752306084732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082F00AtanRatio = N3.frac (480977799814103817) (20528558752306084732) := rfl
  have hInt35 : (20528558752306084732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20528558752306084732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (480977799814103817 : Int) * 20528558752306084732 = (480977799814103817 : Int) * 20528558752306084732 := rfl
  have hBridge38 : ((q11EdgeS004G015082F00AtanReduced - ((q11EdgeS004G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F00AtanReduced * ((q11EdgeS004G015082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082F00AtanDown_exact : rdn q11EdgeS004G015082F00AtanRatio = q11EdgeS004G015082F00AtanDown := by
  have hBridge1 : q11EdgeS004G015082F00AtanRatio = N3.frac (480977799814103817) (20528558752306084732) := rfl
  have hInt2 : 0 < (20528558752306084732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25761218309 : Int) * 20528558752306084732 ≤ (480977799814103817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10434652062221062804 rfl
  have hInt4 : (480977799814103817 : Int) * 1099511627776 < ((25761218309 : Int)+1) * 20528558752306084732 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093906690085021927 rfl
  have hBridge5 : (rdn q11EdgeS004G015082F00AtanRatio) = N3.frac (25761218309) 1099511627776 := root129_rdn_cert (25761218309 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25761218309 : Int) * 1099511627776 = (25761218309 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082F00AtanRatio) = q11EdgeS004G015082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082F00AtanUp_exact : rup q11EdgeS004G015082F00AtanRatio = q11EdgeS004G015082F00AtanUp := by
  have hBridge1 : q11EdgeS004G015082F00AtanRatio = N3.frac (480977799814103817) (20528558752306084732) := rfl
  have hInt2 : 0 < (20528558752306084732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25761218310 : Int)-1) * 20528558752306084732 < (480977799814103817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10434652062221062803 rfl
  have hInt4 : (480977799814103817 : Int) * 1099511627776 ≤ (25761218310 : Int) * 20528558752306084732 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10093906690085021928 rfl
  have hBridge5 : (rup q11EdgeS004G015082F00AtanRatio) = N3.frac (25761218310) 1099511627776 := root129_rup_cert (25761218310 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F00AtanUp = N3.frac (12880609155) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25761218310 : Int) * 549755813888 = (12880609155 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082F00AtanRatio) = q11EdgeS004G015082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082F00AtanH0 : Rat := ((8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G015082F00AtanH1 : Rat := ((2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G015082F00AtanH2 : Rat := ((1223945114600843494417991466139235610066316256175843030972481405073811648493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G015082F00AtanH3 : Rat := ((144626913359918575515199570779667061121583369915855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G015082F00AtanH4 : Rat := ((13292211252442045310392607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G015082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F00AtanP1 : Rat := ((663640368763956819481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G015082F00AtanP2 : Rat := ((440418539053160594216590840047525221109361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G015082F00AtanP3 : Rat := ((292279521667722614644518173532995556231723073088686712036261641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G015082F00AtanP4 : Rat := ((193968489541720343477311623446488528363955911647960594565651108347973652399521828321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G015082F00AtanP5 : Rat := ((128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G015082F00AtanP6 : Rat := ((85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G015082F00AtanH6_exact : hsum (-q11EdgeS004G015082F00AtanDown ^ 2) 6 0 = q11EdgeS004G015082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge8 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (-663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082F00AtanH5_exact : hsum (-q11EdgeS004G015082F00AtanDown ^ 2) 5 1 = q11EdgeS004G015082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge8 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (-663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-663640368763956819481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH6)) = q11EdgeS004G015082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F00AtanDown ^ 2) 5 0 q11EdgeS004G015082F00AtanH6 q11EdgeS004G015082F00AtanH5 q11EdgeS004G015082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1e3a5f6c311245c0 : q11EdgeS004G015082F00AtanH4 = N3.frac (13292211252442045310392607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanH4_exact : hsum (-q11EdgeS004G015082F00AtanDown ^ 2) 4 2 = q11EdgeS004G015082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge8 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (-663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F00AtanH4 = N3.frac (13292211252442045310392607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e3a5f6c311245c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-663640368763956819481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-663640368763956819481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH5) = N3.frac (-663640368763956819481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-663640368763956819481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292211252442045310392607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH5)) = N3.frac (13292211252442045310392607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292211252442045310392607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292211252442045310392607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH5)) = q11EdgeS004G015082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F00AtanDown ^ 2) 4 1 q11EdgeS004G015082F00AtanH5 q11EdgeS004G015082F00AtanH4 q11EdgeS004G015082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f38d15ab76aa6d7 : q11EdgeS004G015082F00AtanH3 = N3.frac (144626913359918575515199570779667061121583369915855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanH3_exact : hsum (-q11EdgeS004G015082F00AtanDown ^ 2) 3 3 = q11EdgeS004G015082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge8 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (-663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F00AtanH3 = N3.frac (144626913359918575515199570779667061121583369915855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f38d15ab76aa6d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F00AtanH4 = N3.frac (13292211252442045310392607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e3a5f6c311245c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-663640368763956819481 : Int) * (13292211252442045310392607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8821247977259055280746808463565403479135976967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH4) = N3.frac (-8821247977259055280746808463565403479135976967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8821247977259055280746808463565403479135976967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144626913359918575515199570779667061121583369915855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH4)) = N3.frac (144626913359918575515199570779667061121583369915855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144626913359918575515199570779667061121583369915855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144626913359918575515199570779667061121583369915855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH4)) = q11EdgeS004G015082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F00AtanDown ^ 2) 3 2 q11EdgeS004G015082F00AtanH4 q11EdgeS004G015082F00AtanH3 q11EdgeS004G015082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a2adc396bfa81f9 : q11EdgeS004G015082F00AtanH2 = N3.frac (1223945114600843494417991466139235610066316256175843030972481405073811648493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanH2_exact : hsum (-q11EdgeS004G015082F00AtanDown ^ 2) 2 4 = q11EdgeS004G015082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge8 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (-663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F00AtanH2 = N3.frac (1223945114600843494417991466139235610066316256175843030972481405073811648493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a2adc396bfa81f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F00AtanH3 = N3.frac (144626913359918575515199570779667061121583369915855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f38d15ab76aa6d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-663640368763956819481 : Int) * (144626913359918575515199570779667061121583369915855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-95980258115369196646740375121384280426016871792181401158338484394771255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH3) = N3.frac (-95980258115369196646740375121384280426016871792181401158338484394771255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-95980258115369196646740375121384280426016871792181401158338484394771255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223945114600843494417991466139235610066316256175843030972481405073811648493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH3)) = N3.frac (1223945114600843494417991466139235610066316256175843030972481405073811648493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223945114600843494417991466139235610066316256175843030972481405073811648493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223945114600843494417991466139235610066316256175843030972481405073811648493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH3)) = q11EdgeS004G015082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F00AtanDown ^ 2) 2 3 q11EdgeS004G015082F00AtanH3 q11EdgeS004G015082F00AtanH2 q11EdgeS004G015082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a7fbc986ee327188 : q11EdgeS004G015082F00AtanH1 = N3.frac (2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanH1_exact : hsum (-q11EdgeS004G015082F00AtanDown ^ 2) 1 5 = q11EdgeS004G015082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge8 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (-663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F00AtanH1 = N3.frac (2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7fbc986ee327188
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F00AtanH2 = N3.frac (1223945114600843494417991466139235610066316256175843030972481405073811648493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a2adc396bfa81f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-663640368763956819481 : Int) * (1223945114600843494417991466139235610066316256175843030972481405073811648493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-812259387200547166715730253244920597159045167623678416342797223341977298223184328452361826692133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH2) = N3.frac (-812259387200547166715730253244920597159045167623678416342797223341977298223184328452361826692133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-812259387200547166715730253244920597159045167623678416342797223341977298223184328452361826692133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH2)) = N3.frac (2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH2)) = q11EdgeS004G015082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F00AtanDown ^ 2) 1 4 q11EdgeS004G015082F00AtanH2 q11EdgeS004G015082F00AtanH1 q11EdgeS004G015082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5bd5781da99139e : q11EdgeS004G015082F00AtanH0 = N3.frac (8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanH0_exact : hsum (-q11EdgeS004G015082F00AtanDown ^ 2) 0 6 = q11EdgeS004G015082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge8 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (-663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F00AtanH0 = N3.frac (8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5bd5781da99139e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F00AtanH1 = N3.frac (2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7fbc986ee327188
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-663640368763956819481 : Int) * (2466252767101450597999534340372587771768964678154310270872490259811321805978416650948068848585053147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1636704895824335588181270663582671161759137176627459005614996792964600467669549788342356115554859370638689065297469956707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH1) = N3.frac (-1636704895824335588181270663582671161759137176627459005614996792964600467669549788342356115554859370638689065297469956707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1636704895824335588181270663582671161759137176627459005614996792964600467669549788342356115554859370638689065297469956707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH1)) = N3.frac (8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F00AtanDown ^ 2)) * q11EdgeS004G015082F00AtanH1)) = q11EdgeS004G015082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F00AtanDown ^ 2) 0 5 q11EdgeS004G015082F00AtanH1 q11EdgeS004G015082F00AtanH0 q11EdgeS004G015082F00AtanH1_exact hBridge33
theorem q11EdgeS004G015082F00AtanP0_exact : (q11EdgeS004G015082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_720cf69c65533099 : q11EdgeS004G015082F00AtanP1 = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanP1_exact : (q11EdgeS004G015082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G015082F00AtanP1 = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_720cf69c65533099
  have hBridge2 : q11EdgeS004G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge10 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (663640368763956819481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F00AtanP0 * (q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (663640368763956819481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (663640368763956819481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F00AtanP0 * (q11EdgeS004G015082F00AtanDown ^ 2)) = q11EdgeS004G015082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00AtanDown ^ 2) 0 q11EdgeS004G015082F00AtanP0 q11EdgeS004G015082F00AtanP1 q11EdgeS004G015082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec1b5b226d66c1b0 : q11EdgeS004G015082F00AtanP2 = N3.frac (440418539053160594216590840047525221109361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanP2_exact : (q11EdgeS004G015082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G015082F00AtanP2 = N3.frac (440418539053160594216590840047525221109361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec1b5b226d66c1b0
  have hBridge2 : q11EdgeS004G015082F00AtanP1 = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_720cf69c65533099
  have hBridge3 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge10 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (663640368763956819481 : Int) * (663640368763956819481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (440418539053160594216590840047525221109361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F00AtanP1 * (q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (440418539053160594216590840047525221109361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440418539053160594216590840047525221109361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (440418539053160594216590840047525221109361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F00AtanP1 * (q11EdgeS004G015082F00AtanDown ^ 2)) = q11EdgeS004G015082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00AtanDown ^ 2) 1 q11EdgeS004G015082F00AtanP1 q11EdgeS004G015082F00AtanP2 q11EdgeS004G015082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_298fcc9d4b79bb99 : q11EdgeS004G015082F00AtanP3 = N3.frac (292279521667722614644518173532995556231723073088686712036261641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanP3_exact : (q11EdgeS004G015082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G015082F00AtanP3 = N3.frac (292279521667722614644518173532995556231723073088686712036261641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_298fcc9d4b79bb99
  have hBridge2 : q11EdgeS004G015082F00AtanP2 = N3.frac (440418539053160594216590840047525221109361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec1b5b226d66c1b0
  have hBridge3 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge10 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (440418539053160594216590840047525221109361 : Int) * (663640368763956819481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (292279521667722614644518173532995556231723073088686712036261641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F00AtanP2 * (q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (292279521667722614644518173532995556231723073088686712036261641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292279521667722614644518173532995556231723073088686712036261641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (292279521667722614644518173532995556231723073088686712036261641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F00AtanP2 * (q11EdgeS004G015082F00AtanDown ^ 2)) = q11EdgeS004G015082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00AtanDown ^ 2) 2 q11EdgeS004G015082F00AtanP2 q11EdgeS004G015082F00AtanP3 q11EdgeS004G015082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2c96809101b7e54 : q11EdgeS004G015082F00AtanP4 = N3.frac (193968489541720343477311623446488528363955911647960594565651108347973652399521828321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanP4_exact : (q11EdgeS004G015082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G015082F00AtanP4 = N3.frac (193968489541720343477311623446488528363955911647960594565651108347973652399521828321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2c96809101b7e54
  have hBridge2 : q11EdgeS004G015082F00AtanP3 = N3.frac (292279521667722614644518173532995556231723073088686712036261641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_298fcc9d4b79bb99
  have hBridge3 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge10 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292279521667722614644518173532995556231723073088686712036261641 : Int) * (663640368763956819481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (193968489541720343477311623446488528363955911647960594565651108347973652399521828321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F00AtanP3 * (q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (193968489541720343477311623446488528363955911647960594565651108347973652399521828321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193968489541720343477311623446488528363955911647960594565651108347973652399521828321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (193968489541720343477311623446488528363955911647960594565651108347973652399521828321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F00AtanP3 * (q11EdgeS004G015082F00AtanDown ^ 2)) = q11EdgeS004G015082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00AtanDown ^ 2) 3 q11EdgeS004G015082F00AtanP3 q11EdgeS004G015082F00AtanP4 q11EdgeS004G015082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4aafb86c573793c3 : q11EdgeS004G015082F00AtanP5 = N3.frac (128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanP5_exact : (q11EdgeS004G015082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G015082F00AtanP5 = N3.frac (128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4aafb86c573793c3
  have hBridge2 : q11EdgeS004G015082F00AtanP4 = N3.frac (193968489541720343477311623446488528363955911647960594565651108347973652399521828321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2c96809101b7e54
  have hBridge3 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge10 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193968489541720343477311623446488528363955911647960594565651108347973652399521828321 : Int) * (663640368763956819481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F00AtanP4 * (q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F00AtanP4 * (q11EdgeS004G015082F00AtanDown ^ 2)) = q11EdgeS004G015082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00AtanDown ^ 2) 4 q11EdgeS004G015082F00AtanP4 q11EdgeS004G015082F00AtanP5 q11EdgeS004G015082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea6efa6e7a4fc642 : q11EdgeS004G015082F00AtanP6 = N3.frac (85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanP6_exact : (q11EdgeS004G015082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G015082F00AtanP6 = N3.frac (85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea6efa6e7a4fc642
  have hBridge2 : q11EdgeS004G015082F00AtanP5 = N3.frac (128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4aafb86c573793c3
  have hBridge3 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25761218309 : Int) * (25761218309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (663640368763956819481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F00AtanDown ^ 2) = (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanDown) := pow_two q11EdgeS004G015082F00AtanDown
  have hBridge10 : (q11EdgeS004G015082F00AtanDown ^ 2) = N3.frac (663640368763956819481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128725319928054990448195770294786947003726222868508070088931318868049660116143228869307002017345270321401 : Int) * (663640368763956819481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F00AtanP5 * (q11EdgeS004G015082F00AtanDown ^ 2)) = N3.frac (85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F00AtanP5 * (q11EdgeS004G015082F00AtanDown ^ 2)) = q11EdgeS004G015082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F00AtanDown ^ 2) 5 q11EdgeS004G015082F00AtanP5 q11EdgeS004G015082F00AtanP6 q11EdgeS004G015082F00AtanP5_exact hBridge19
def q11EdgeS004G015082F00AtanSeries : QI := ⟨((3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451 : Rat) / (45045 * 2 ^ 520)), ((3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G015082F00AtanShifted : QI := ⟨((3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G015082F00AtanPositive : QI := ⟨((19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G015082F00AtanValue : QI := ⟨((1431995431529 : Rat) / 1099511627776), ((1431995431531 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d3ff33e693e08408 : q11EdgeS004G015082F00AtanSeries.lo = N3.frac (3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d721e631ddfafafe : q11EdgeS004G015082F00AtanSeries.hi = N3.frac (3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanSeries_exact : atser q11EdgeS004G015082F00AtanRatio = q11EdgeS004G015082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082F00AtanRatio q11EdgeS004G015082F00AtanDown q11EdgeS004G015082F00AtanUp q11EdgeS004G015082F00AtanH0 q11EdgeS004G015082F00AtanP6 q11EdgeS004G015082F00AtanSeries
    q11EdgeS004G015082F00AtanDown_exact q11EdgeS004G015082F00AtanUp_exact q11EdgeS004G015082F00AtanH0_exact q11EdgeS004G015082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F00AtanDown = N3.frac (25761218309) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082F00AtanUp = N3.frac (12880609155) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G015082F00AtanH0 = N3.frac (8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5bd5781da99139e
  have hBridge7 : q11EdgeS004G015082F00AtanP6 = N3.frac (85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea6efa6e7a4fc642
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25761218309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25761218309 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G015082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25761218309 : Int) * (8945859122675313927569578660326853473390671434976632012952619673620379409820685189603378793000122726554765801820272594591133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (230456229820797974213228129655827829623072009280523315599230551085582922367799249713335698210497082622569633265059471891152029808654097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanH0) = N3.frac (230456229820797974213228129655827829623072009280523315599230551085582922367799249713335698210497082622569633265059471891152029808654097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25761218309 : Int) * (85427318786312733384188204179749353360391661743187499123090966881039219066438078599426960915017394660888381425343690608012881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2200711808806739245856584696617189368818632351909536658429692460688340155161386517830338902432173500391556617779939399108772772125038229 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanP6) = N3.frac (2200711808806739245856584696617189368818632351909536658429692460688340155161386517830338902432173500391556617779939399108772772125038229) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2200711808806739245856584696617189368818632351909536658429692460688340155161386517830338902432173500391556617779939399108772772125038229 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2200711808806739245856584696617189368818632351909536658429692460688340155161386517830338902432173500391556617779939399108772772125038229 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanP6) / (13 : Rat)) = N3.frac (2200711808806739245856584696617189368818632351909536658429692460688340155161386517830338902432173500391556617779939399108772772125038229) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((230456229820797974213228129655827829623072009280523315599230551085582922367799249713335698210497082622569633265059471891152029808654097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2200711808806739245856584696617189368818632351909536658429692460688340155161386517830338902432173500391556617779939399108772772125038229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanH0) - ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanP6) / (13 : Rat))) = N3.frac (3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((230456229820797974213228129655827829623072009280523315599230551085582922367799249713335698210497082622569633265059471891152029808654097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2200711808806739245856584696617189368818632351909536658429692460688340155161386517830338902432173500391556617779939399108772772125038229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3621858324778271975156606042030903323882785699112977411575736494474172180584910828659832839848133843608234177966123439495604622978803026517501736064179174303421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanH0) + ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanP6) / (13 : Rat))) = N3.frac (3621858324778271975156606042030903323882785699112977411575736494474172180584910828659832839848133843608234177966123439495604622978803026517501736064179174303421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12880609155 : Int) * 1099511627776 - (25761218309 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G015082F00AtanUp - q11EdgeS004G015082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3621858324778271975156606042030903323882785699112977411575736494474172180584910828659832839848133843608234177966123439495604622978803026517501736064179174303421 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanH0) + ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F00AtanUp - q11EdgeS004G015082F00AtanDown)) = N3.frac (3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G015082F00AtanSeries.lo = N3.frac (3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3ff33e693e08408
  have hBridge52 : q11EdgeS004G015082F00AtanSeries.hi = N3.frac (3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d721e631ddfafafe
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanH0) - ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanP6) / (13 : Rat))) = q11EdgeS004G015082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanH0) + ((q11EdgeS004G015082F00AtanDown * q11EdgeS004G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F00AtanUp - q11EdgeS004G015082F00AtanDown)) = q11EdgeS004G015082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3450ed9d1deb4f01 : q11EdgeS004G015082F00AtanShifted.lo = N3.frac (3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_021855ee69cafb49 : q11EdgeS004G015082F00AtanShifted.hi = N3.frac (3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanShifted_exact : atanS q11EdgeS004G015082F00AtanReduced = q11EdgeS004G015082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082F00AtanReduced q11EdgeS004G015082F00AtanRatio q11EdgeS004G015082F00AtanIndex q11EdgeS004G015082F00AtanSeries q11EdgeS004G015082F00AtanShifted
    q11EdgeS004G015082F00AtanIndex_exact q11EdgeS004G015082F00AtanRatio_exact q11EdgeS004G015082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082F00AtanSeries.lo = N3.frac (3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3ff33e693e08408
  have hBridge9 : q11EdgeS004G015082F00AtanSeries.hi = N3.frac (3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d721e631ddfafafe
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3621858324778271975141355109195872620908999567165420289249823372275439091541993059907262642572865435039669929372268477137891135617588046481677940753352659376451 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G015082F00AtanSeries.lo) = N3.frac (3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3621858324918891138605589912093487371098818875355423014912080119964622905831235698634969182206453032020729173807017843607968384307128480581975276875801015281341 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G015082F00AtanSeries.hi) = N3.frac (3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082F00AtanShifted.lo = N3.frac (3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3450ed9d1deb4f01
  have hBridge21 : q11EdgeS004G015082F00AtanShifted.hi = N3.frac (3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_021855ee69cafb49
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G015082F00AtanSeries.lo) = q11EdgeS004G015082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G015082F00AtanSeries.hi) = q11EdgeS004G015082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3b589d9fa1c87cdb : q11EdgeS004G015082F00AtanPositive.lo = N3.frac (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9985a685dad6c92c : q11EdgeS004G015082F00AtanPositive.hi = N3.frac (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F00AtanPositive_exact : atanP q11EdgeS004G015082F00AtanMagnitude = q11EdgeS004G015082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082F00AtanMagnitude q11EdgeS004G015082F00AtanReduced q11EdgeS004G015082F00AtanShifted q11EdgeS004G015082F00AtanPositive
    q11EdgeS004G015082F00AtanReduced_exact q11EdgeS004G015082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F00AtanMagnitude = N3.frac (4801956306435896183) (1320733526562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt7 : (1 : Int) * 1320733526562500000 < (4801956306435896183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3481222779873396182 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082F00AtanShifted.lo = N3.frac (3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3450ed9d1deb4f01
  have hBridge24 : q11EdgeS004G015082F00AtanShifted.hi = N3.frac (3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_021855ee69cafb49
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3957614772626230895865859993323286208456827406796983092053153724262062515799449979178640704553843016296989254168404758546465313581113022629965661041330932518153966790057535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F00AtanShifted.hi) = N3.frac (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3957614772612820407377332732209337570990284301701632437152206300252344669267065464823294088540341370841731843790106515319552856969845008737736628899464668925870012445844690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F00AtanShifted.lo) = N3.frac (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082F00AtanPositive.lo = N3.frac (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b589d9fa1c87cdb
  have hBridge46 : q11EdgeS004G015082F00AtanPositive.hi = N3.frac (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9985a685dad6c92c
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F00AtanShifted.hi) = q11EdgeS004G015082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F00AtanShifted.lo) = q11EdgeS004G015082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082F00AtanValue_exact : atanI q11EdgeS004G015082F00AtanArgument = q11EdgeS004G015082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082F00AtanArgument q11EdgeS004G015082F00AtanMagnitude q11EdgeS004G015082F00AtanPositive q11EdgeS004G015082F00AtanValue
    q11EdgeS004G015082F00AtanMagnitude_exact q11EdgeS004G015082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F00AtanArgument = N3.frac (4801956306435896183) (1320733526562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt7 : (0 : Int) * 1320733526562500000 ≤ (4801956306435896183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4801956306435896183 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F00AtanPositive.lo = N3.frac (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b589d9fa1c87cdb
  have hBridge10 : q11EdgeS004G015082F00AtanPositive.hi = N3.frac (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9985a685dad6c92c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1431995431529 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3572752498656386039840467023319992681958230781724159764385015123081115590776543678220239993461896483249803722998428755777936773359090910234614106764113936072957197164899991552 rfl
  have hInt13 : (19203758205834266034107108634542112248472605407134943465834628602410554638385251673429965243146044335189687571829448335863763901878619072777138110937284011625330952942088476627 : Int) * 1099511627776 < ((1431995431529 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11172235494611785013633945966039927699201633314676825579842470844507919095128312854251450137420138792636365345654165584083082358751849842774104245762230255927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G015082F00AtanPositive.lo) = N3.frac (1431995431529) 1099511627776 := root129_rdn_cert (1431995431529 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1431995431531 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3572752613741562504794019859136465355342826078085711315240397334000949289774173735985840498152844151712677473696791483017963947625441262322191286885541005213317128443444330495 rfl
  have hInt17 : (19203758205847676522669360835622401741206520577177093722641375346902277411638773617623257032589070263307303432862156755470107203833150058368672238739704978982658499048933042221 : Int) * 1099511627776 ≤ (1431995431531 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11172235379526608548680393130223455025817038018315274028987088633588085396130682796485849632729191124173491594955802856843055184485499490686527065640803186786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G015082F00AtanPositive.hi) = N3.frac (1431995431531) 1099511627776 := root129_rup_cert (1431995431531 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082F00AtanValue.lo = N3.frac (1431995431529) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G015082F00AtanValue.hi = N3.frac (1431995431531) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1431995431529 : Int) * 1099511627776 = (1431995431529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082F00AtanPositive.lo) = q11EdgeS004G015082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1431995431531 : Int) * 1099511627776 = (1431995431531 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082F00AtanPositive.hi) = q11EdgeS004G015082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082F00 : EV := ⟨⟨((1032642640447 : Rat) / 1099511627776), ((516321320227 : Rat) / 549755813888)⟩, ⟨((2199226134091 : Rat) / 2199023255552), ((1099613067047 : Rat) / 1099511627776)⟩, ⟨((1431995431529 : Rat) / 1099511627776), ((1431995431531 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G015082F00AtU_exact : edge q11EdgeS004G015082F00U q11EdgeS004G015082Y = q11EdgeS004G015082F00 := by
  refine q11Edge082_exact q11EdgeS004G015082F00U q11EdgeS004G015082Y q11EdgeS004G015082F00LogArgument q11EdgeS004G015082F00AtanArgument q11EdgeS004G015082F00LogValue q11EdgeS004G015082F00AtanValue q11EdgeS004G015082F00
    q11EdgeS004G015082F00LogArgument_exact q11EdgeS004G015082F00AtanArgument_exact q11EdgeS004G015082F00LogValue_exact q11EdgeS004G015082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F00U = N3.frac (14405868919307688549) (5495913327066005000) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (14405868919307688549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14405868919307688549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082F00LogValue.lo = N3.frac (2199226134091) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G015082F00LogValue.hi = N3.frac (1099613067047) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2199226134091 : Int) * (2199023255552 : Int) = (2199226134091 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.lo) = N3.frac (2199226134091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1099613067047 : Int) * (1099511627776 : Int) = (1099613067047 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.hi) = N3.frac (1099613067047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082F00AtanValue.lo = N3.frac (1431995431529) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G015082F00AtanValue.hi = N3.frac (1431995431531) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2199226134091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (202878539 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.lo) - (1 : Rat)) = N3.frac (202878539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14405868919307688549 : Int) * (202878539 : Int) * (12085641216716310071486709760000 : Int) = (2922641639374652744288149911 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.lo) - (1 : Rat))) = N3.frac (2922641639374652744288149911) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (1431995431529 : Int) * (302141030417907751787167744 : Int) = (283692656445702775723359375 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082F00AtanValue.lo) = N3.frac (283692656445702775723359375) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2922641639374652744288149911 : Int) * 302141030417907751787167744 + (283692656445702775723359375 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (11350628899467485681678663149911 : Int) * 12085641216716310071486709760000 * 302141030417907751787167744 := rfl
  have hBridge57 : ((q11EdgeS004G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F00AtanValue.lo)) = N3.frac (11350628899467485681678663149911) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1099613067047 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (101439271 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.hi) - (1 : Rat)) = N3.frac (101439271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14405868919307688549 : Int) * (101439271 : Int) * (6042820608358155035743354880000 : Int) = (1461320841296129751105607779 : Int) * 5495913327066005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.hi) - (1 : Rat))) = N3.frac (1461320841296129751105607779) (6042820608358155035743354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (1431995431531 : Int) * (302141030417907751787167744 : Int) = (283692656446098995781328125 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082F00AtanValue.hi) = N3.frac (283692656446098995781328125) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1461320841296129751105607779 : Int) * 302141030417907751787167744 + (283692656446098995781328125 : Int) * 6042820608358155035743354880000) * (6042820608358155035743354880000 : Int) = (5675314449763276045377668107779 : Int) * 6042820608358155035743354880000 * 302141030417907751787167744 := rfl
  have hBridge77 : ((q11EdgeS004G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F00AtanValue.hi)) = N3.frac (5675314449763276045377668107779) (6042820608358155035743354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1032642640447 : Int) * 12085641216716310071486709760000 ≤ (11350628899467485681678663149911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9778454297664606691505456807936 rfl
  have hInt80 : (11350628899467485681678663149911 : Int) * 1099511627776 < ((1032642640447 : Int)+1) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2307186919051703379981252952063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F00AtanValue.lo))) = N3.frac (1032642640447) 1099511627776 := root129_rdn_cert (1032642640447 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6042820608358155035743354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1032642640454 : Int)-1) * 6042820608358155035743354880000 < (5675314449763276045377668107779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104405294071324931347137429503 rfl
  have hInt84 : (5675314449763276045377668107779 : Int) * 1099511627776 ≤ (1032642640454 : Int) * 6042820608358155035743354880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4938415314286830104396217450496 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F00AtanValue.hi))) = N3.frac (1032642640454) 1099511627776 := root129_rup_cert (1032642640454 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082F00.g.lo = N3.frac (1032642640447) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1032642640447 : Int) * 1099511627776 = (1032642640447 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F00AtanValue.lo))) = q11EdgeS004G015082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082F00.g.hi = N3.frac (516321320227) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1032642640454 : Int) * 549755813888 = (516321320227 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F00AtanValue.hi))) = q11EdgeS004G015082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082F00.l.lo = N3.frac (2199226134091) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2199226134091 : Int) * 2199023255552 = (2199226134091 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.lo) = q11EdgeS004G015082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082F00.l.hi = N3.frac (1099613067047) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1099613067047 : Int) * 1099511627776 = (1099613067047 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F00LogValue.hi) = q11EdgeS004G015082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082F00.a.lo = N3.frac (1431995431529) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1431995431529 : Int) * 1099511627776 = (1431995431529 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G015082F00AtanValue.lo = q11EdgeS004G015082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082F00.a.hi = N3.frac (1431995431531) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1431995431531 : Int) * 1099511627776 = (1431995431531 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G015082F00AtanValue.hi = q11EdgeS004G015082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082F00_exact : edge (q11EdgeS004G015082X + frequencyEdge 0) q11EdgeS004G015082Y = q11EdgeS004G015082F00 := by
  rw [q11EdgeS004G015082F00U_exact]
  exact q11EdgeS004G015082F00AtU_exact

end Li2Lean.P0.Q11Data
end
