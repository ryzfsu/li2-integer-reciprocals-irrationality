/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082P01U : Rat := ((306279573448488705343 : Rat) / 177435598917576722500)
def q11EdgeS004G017082P01LogArgument : Rat := ((111166458249860701671422398398240276747649 : Rat) / 31483391763239153777282151673842006250000)
def q11EdgeS004G017082P01AtanArgument : Rat := ((306279573448488705343 : Rat) / 131754624731250000000)
theorem q11EdgeS004G017082P01U_exact : q11EdgeS004G017082X - pinnedEdge 1 = q11EdgeS004G017082P01U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (12 : Int) * 354871197835153445000) * (177435598917576722500 : Int) = (306279573448488705343 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 1) = N3.frac (306279573448488705343) (177435598917576722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P01U = N3.frac (306279573448488705343) (177435598917576722500) := rfl
  have hInt9 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (306279573448488705343 : Int) * 177435598917576722500 = (306279573448488705343 : Int) * 177435598917576722500 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 1) = q11EdgeS004G017082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P01LogArgument_exact : q11EdgeS004G017082P01U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P01LogArgument := by
  have hBridge1 : q11EdgeS004G017082P01U = N3.frac (306279573448488705343) (177435598917576722500) := rfl
  have hInt2 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306279573448488705343 : Int) * (306279573448488705343 : Int) * (31483391763239153777282151673842006250000 : Int) = (93807177111788187536695835898240276747649 : Int) * 177435598917576722500 * 177435598917576722500 := rfl
  have hBridge6 : (q11EdgeS004G017082P01U * q11EdgeS004G017082P01U) = N3.frac (93807177111788187536695835898240276747649) (31483391763239153777282151673842006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01U ^ 2) = (q11EdgeS004G017082P01U * q11EdgeS004G017082P01U) := pow_two q11EdgeS004G017082P01U
  have hBridge8 : (q11EdgeS004G017082P01U ^ 2) = N3.frac (93807177111788187536695835898240276747649) (31483391763239153777282151673842006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((93807177111788187536695835898240276747649 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 31483391763239153777282151673842006250000) * (31483391763239153777282151673842006250000 : Int) = (111166458249860701671422398398240276747649 : Int) * 31483391763239153777282151673842006250000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P01U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (111166458249860701671422398398240276747649) (31483391763239153777282151673842006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P01LogArgument = N3.frac (111166458249860701671422398398240276747649) (31483391763239153777282151673842006250000) := rfl
  have hInt23 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111166458249860701671422398398240276747649 : Int) * 31483391763239153777282151673842006250000 = (111166458249860701671422398398240276747649 : Int) * 31483391763239153777282151673842006250000 := rfl
  have hBridge26 : ((q11EdgeS004G017082P01U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P01AtanArgument_exact : q11EdgeS004G017082P01U / q11EdgeS004G017082Y = q11EdgeS004G017082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P01U = N3.frac (306279573448488705343) (177435598917576722500) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (306279573448488705343 : Int) * 70974239567030689 * (131754624731250000000 : Int) = (306279573448488705343 : Int) * 177435598917576722500 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P01U / q11EdgeS004G017082Y) = N3.frac (306279573448488705343) (131754624731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P01AtanArgument = N3.frac (306279573448488705343) (131754624731250000000) := rfl
  have hInt10 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (306279573448488705343 : Int) * 131754624731250000000 = (306279573448488705343 : Int) * 131754624731250000000 := rfl
  have hBridge13 : (q11EdgeS004G017082P01U / q11EdgeS004G017082Y) = q11EdgeS004G017082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P01LogK : Int := 2
def q11EdgeS004G017082P01LogDown : Rat := ((970581683063 : Rat) / 1099511627776)
def q11EdgeS004G017082P01LogUp : Rat := ((121322710383 : Rat) / 137438953472)
def q11EdgeS004G017082P01LogY : Rat := ((-128929944713 : Rat) / 2070093310839)
theorem q11EdgeS004G017082P01LogK_exact : logRed q11EdgeS004G017082P01LogArgument = q11EdgeS004G017082P01LogK := by
  have hBridge1 : q11EdgeS004G017082P01LogArgument = N3.frac (111166458249860701671422398398240276747649) (31483391763239153777282151673842006250000) := rfl
  have hInt2 : (31483391763239153777282151673842006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14775474391244464011236328506584960645151 : Int) * 111166458249860701671422398398240276747649 + (52171543948896693509028038287978771482090 : Int) * 31483391763239153777282151673842006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P01LogArgument.num = (111166458249860701671422398398240276747649 : Int) ∧ q11EdgeS004G017082P01LogArgument.den = (31483391763239153777282151673842006250000 : Nat) := N3.canonical hInt2 (-14775474391244464011236328506584960645151) (52171543948896693509028038287978771482090) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 111166458249860701671422398398240276747649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (111166458249860701671422398398240276747649 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 111166458249860701671422398398240276747649 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 31483391763239153777282151673842006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31483391763239153777282151673842006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31483391763239153777282151673842006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111166458249860701671422398398240276747649 : Int) * 1 * (125933567052956615109128606695368025000000 : Int) = (111166458249860701671422398398240276747649 : Int) * 31483391763239153777282151673842006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P01LogArgument / pow2z (2 : Int)) = N3.frac (111166458249860701671422398398240276747649) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (111166458249860701671422398398240276747649 : Int) * 3 ≤ (4 : Int) * 125933567052956615109128606695368025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170234893462244355422247231586751269757053 rfl
  have hBridge42 : (q11EdgeS004G017082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt45 : (2 : Int) * 125933567052956615109128606695368025000000 ≤ (111166458249860701671422398398240276747649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81632240643668874796009981803984780242947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 111166458249860701671422398398240276747649 : Int) - (Nat.log2 31483391763239153777282151673842006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G017082P01LogDown_exact : rdn (q11EdgeS004G017082P01LogArgument / pow2z q11EdgeS004G017082P01LogK) = q11EdgeS004G017082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogArgument = N3.frac (111166458249860701671422398398240276747649) (31483391763239153777282151673842006250000) := rfl
  have hInt10 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111166458249860701671422398398240276747649 : Int) * 1 * (125933567052956615109128606695368025000000 : Int) = (111166458249860701671422398398240276747649 : Int) * 31483391763239153777282151673842006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P01LogArgument / pow2z q11EdgeS004G017082P01LogK) = N3.frac (111166458249860701671422398398240276747649) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125933567052956615109128606695368025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (970581683063 : Int) * 125933567052956615109128606695368025000000 ≤ (111166458249860701671422398398240276747649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11287877061626662404673550078014596098624 rfl
  have hInt18 : (111166458249860701671422398398240276747649 : Int) * 1099511627776 < ((970581683063 : Int)+1) * 125933567052956615109128606695368025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114645689991329952704455056617353428901375 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P01LogArgument / pow2z q11EdgeS004G017082P01LogK)) = N3.frac (970581683063) 1099511627776 := root129_rdn_cert (970581683063 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P01LogDown = N3.frac (970581683063) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (970581683063 : Int) * 1099511627776 = (970581683063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P01LogArgument / pow2z q11EdgeS004G017082P01LogK)) = q11EdgeS004G017082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P01LogUp_exact : rup (q11EdgeS004G017082P01LogArgument / pow2z q11EdgeS004G017082P01LogK) = q11EdgeS004G017082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogArgument = N3.frac (111166458249860701671422398398240276747649) (31483391763239153777282151673842006250000) := rfl
  have hInt10 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111166458249860701671422398398240276747649 : Int) * 1 * (125933567052956615109128606695368025000000 : Int) = (111166458249860701671422398398240276747649 : Int) * 31483391763239153777282151673842006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P01LogArgument / pow2z q11EdgeS004G017082P01LogK) = N3.frac (111166458249860701671422398398240276747649) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125933567052956615109128606695368025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((970581683064 : Int)-1) * 125933567052956615109128606695368025000000 < (111166458249860701671422398398240276747649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11287877061626662404673550078014596098623 rfl
  have hInt18 : (111166458249860701671422398398240276747649 : Int) * 1099511627776 ≤ (970581683064 : Int) * 125933567052956615109128606695368025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114645689991329952704455056617353428901376 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P01LogArgument / pow2z q11EdgeS004G017082P01LogK)) = N3.frac (970581683064) 1099511627776 := root129_rup_cert (970581683064 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P01LogUp = N3.frac (121322710383) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (970581683064 : Int) * 137438953472 = (121322710383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P01LogArgument / pow2z q11EdgeS004G017082P01LogK)) = q11EdgeS004G017082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P01LogY_exact : logCoordinate q11EdgeS004G017082P01LogDown = q11EdgeS004G017082P01LogY := by
  have hBridge1 : q11EdgeS004G017082P01LogDown = N3.frac (970581683063) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((970581683063 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-128929944713 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P01LogDown - (1 : Rat)) = N3.frac (-128929944713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((970581683063 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2070093310839 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P01LogDown + (1 : Rat)) = N3.frac (2070093310839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-128929944713 : Int) * 1099511627776 * (2070093310839 : Int) = (-128929944713 : Int) * 1099511627776 * (2070093310839 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P01LogDown - (1 : Rat)) / (q11EdgeS004G017082P01LogDown + (1 : Rat))) = N3.frac (-128929944713) (2070093310839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P01LogDown = ((q11EdgeS004G017082P01LogDown - (1 : Rat)) / (q11EdgeS004G017082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P01LogDown = N3.frac (-128929944713) (2070093310839) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt23 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-128929944713 : Int) * 2070093310839 = (-128929944713 : Int) * 2070093310839 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P01LogDown = q11EdgeS004G017082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P01LogH0 : Rat := ((557086262241607072969020360019421723989563638877933431338749704889662807699906706144783848753073836589175952506135041715267532 : Rat) / 556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385)
def q11EdgeS004G017082P01LogH1 : Rat := ((43378174808080615042677546422229184957672737582273177103211197921858208631317584504669632187454905163 : Rat) / 129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185)
def q11EdgeS004G017082P01LogH2 : Rat := ((6076248868438001045934965064207845462180098393413936901791420484802521611872 : Rat) / 30297044274885656591532619444450374301372681591716335644501643422110545999985)
def q11EdgeS004G017082P01LogH3 : Rat := ((202611847715971795458838411165882254892219036276375 : Rat) / 1414003268100531214868057772740429354845873473736557)
def q11EdgeS004G017082P01LogH4 : Rat := ((5254195094130819394843828 : Rat) / 47138149471384099423723131)
def q11EdgeS004G017082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P01LogP1 : Rat := ((16622930643697236652369 : Rat) / 4285286315580372674883921)
def q11EdgeS004G017082P01LogP2 : Rat := ((276321823185168626477660916235940729753312161 : Rat) / 18363678806500405387896854191434147465530824334241)
def q11EdgeS004G017082P01LogP3 : Rat := ((4593278502147029127171856501397925447745971186406147809325497159409 : Rat) / 78693621493209497640344466089481491691877095043419053622082190706780638961)
def q11EdgeS004G017082P01LogP4 : Rat := ((76353749968375593895714086531954388465551537622253655849940681670924434429289949910489921 : Rat) / 337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081)
def q11EdgeS004G017082P01LogP5 : Rat := ((1269223090110507573726159274083468123692639071397447395315735864162102677507549355042060786650794886714755272849 : Rat) / 1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601)
def q11EdgeS004G017082P01LogP6 : Rat := ((21098207398286055462034242618836965764829744788720670420402609357076024362968806827784974109320755156753825975513326570545327957229281 : Rat) / 6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521)
theorem q11EdgeS004G017082P01LogH6_exact : hsum (q11EdgeS004G017082P01LogY ^ 2) 6 0 = q11EdgeS004G017082P01LogH6 := by
  have hBridge1 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt2 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge6 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge8 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P01LogH5_exact : hsum (q11EdgeS004G017082P01LogY ^ 2) 5 1 = q11EdgeS004G017082P01LogH5 := by
  have hBridge1 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt2 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge6 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge8 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16622930643697236652369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4285286315580372674883921 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH6)) = q11EdgeS004G017082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 5 0 q11EdgeS004G017082P01LogH6 q11EdgeS004G017082P01LogH5 q11EdgeS004G017082P01LogH6_exact hBridge32
theorem q11EdgeS004G017082P01LogH4_exact : hsum (q11EdgeS004G017082P01LogY ^ 2) 4 2 = q11EdgeS004G017082P01LogH4 := by
  have hBridge1 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt2 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge6 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge8 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogH4 = N3.frac (5254195094130819394843828) (47138149471384099423723131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47138149471384099423723131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16622930643697236652369 : Int) * (1 : Int) * (47138149471384099423723131 : Int) = (16622930643697236652369 : Int) * 4285286315580372674883921 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH5) = N3.frac (16622930643697236652369) (47138149471384099423723131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47138149471384099423723131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47138149471384099423723131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47138149471384099423723131 + (16622930643697236652369 : Int) * 9) * (47138149471384099423723131 : Int) = (5254195094130819394843828 : Int) * 9 * 47138149471384099423723131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH5)) = N3.frac (5254195094130819394843828) (47138149471384099423723131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47138149471384099423723131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47138149471384099423723131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5254195094130819394843828 : Int) * 47138149471384099423723131 = (5254195094130819394843828 : Int) * 47138149471384099423723131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH5)) = q11EdgeS004G017082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 4 1 q11EdgeS004G017082P01LogH5 q11EdgeS004G017082P01LogH4 q11EdgeS004G017082P01LogH5_exact hBridge32
theorem q11EdgeS004G017082P01LogH3_exact : hsum (q11EdgeS004G017082P01LogY ^ 2) 3 3 = q11EdgeS004G017082P01LogH3 := by
  have hBridge1 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt2 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge6 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge8 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogH3 = N3.frac (202611847715971795458838411165882254892219036276375) (1414003268100531214868057772740429354845873473736557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P01LogH4 = N3.frac (5254195094130819394843828) (47138149471384099423723131) := rfl
  have hInt19 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47138149471384099423723131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (202000466871504459266865396105775622120839067676651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16622930643697236652369 : Int) * (5254195094130819394843828 : Int) * (202000466871504459266865396105775622120839067676651 : Int) = (87340120638190884567573580015233253054281228532 : Int) * 4285286315580372674883921 * 47138149471384099423723131 := rfl
  have hBridge23 : ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH4) = N3.frac (87340120638190884567573580015233253054281228532) (202000466871504459266865396105775622120839067676651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202000466871504459266865396105775622120839067676651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1414003268100531214868057772740429354845873473736557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 202000466871504459266865396105775622120839067676651 + (87340120638190884567573580015233253054281228532 : Int) * 7) * (1414003268100531214868057772740429354845873473736557 : Int) = (202611847715971795458838411165882254892219036276375 : Int) * 7 * 202000466871504459266865396105775622120839067676651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH4)) = N3.frac (202611847715971795458838411165882254892219036276375) (1414003268100531214868057772740429354845873473736557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1414003268100531214868057772740429354845873473736557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1414003268100531214868057772740429354845873473736557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202611847715971795458838411165882254892219036276375 : Int) * 1414003268100531214868057772740429354845873473736557 = (202611847715971795458838411165882254892219036276375 : Int) * 1414003268100531214868057772740429354845873473736557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH4)) = q11EdgeS004G017082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 3 2 q11EdgeS004G017082P01LogH4 q11EdgeS004G017082P01LogH3 q11EdgeS004G017082P01LogH4_exact hBridge32
theorem q11EdgeS004G017082P01LogH2_exact : hsum (q11EdgeS004G017082P01LogY ^ 2) 2 4 = q11EdgeS004G017082P01LogH2 := by
  have hBridge1 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt2 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge6 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge8 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogH2 = N3.frac (6076248868438001045934965064207845462180098393413936901791420484802521611872) (30297044274885656591532619444450374301372681591716335644501643422110545999985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P01LogH3 = N3.frac (202611847715971795458838411165882254892219036276375) (1414003268100531214868057772740429354845873473736557) := rfl
  have hInt19 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1414003268100531214868057772740429354845873473736557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6059408854977131318306523888890074860274536318343267128900328684422109199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16622930643697236652369 : Int) * (202611847715971795458838411165882254892219036276375 : Int) * (6059408854977131318306523888890074860274536318343267128900328684422109199997 : Int) = (3368002692173945525688235063554120381112415014133954578218360076082482375 : Int) * 4285286315580372674883921 * 1414003268100531214868057772740429354845873473736557 := rfl
  have hBridge23 : ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH3) = N3.frac (3368002692173945525688235063554120381112415014133954578218360076082482375) (6059408854977131318306523888890074860274536318343267128900328684422109199997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6059408854977131318306523888890074860274536318343267128900328684422109199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30297044274885656591532619444450374301372681591716335644501643422110545999985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6059408854977131318306523888890074860274536318343267128900328684422109199997 + (3368002692173945525688235063554120381112415014133954578218360076082482375 : Int) * 5) * (30297044274885656591532619444450374301372681591716335644501643422110545999985 : Int) = (6076248868438001045934965064207845462180098393413936901791420484802521611872 : Int) * 5 * 6059408854977131318306523888890074860274536318343267128900328684422109199997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH3)) = N3.frac (6076248868438001045934965064207845462180098393413936901791420484802521611872) (30297044274885656591532619444450374301372681591716335644501643422110545999985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30297044274885656591532619444450374301372681591716335644501643422110545999985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30297044274885656591532619444450374301372681591716335644501643422110545999985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6076248868438001045934965064207845462180098393413936901791420484802521611872 : Int) * 30297044274885656591532619444450374301372681591716335644501643422110545999985 = (6076248868438001045934965064207845462180098393413936901791420484802521611872 : Int) * 30297044274885656591532619444450374301372681591716335644501643422110545999985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH3)) = q11EdgeS004G017082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 2 3 q11EdgeS004G017082P01LogH3 q11EdgeS004G017082P01LogH2 q11EdgeS004G017082P01LogH3_exact hBridge32
theorem q11EdgeS004G017082P01LogH1_exact : hsum (q11EdgeS004G017082P01LogY ^ 2) 1 5 = q11EdgeS004G017082P01LogH1 := by
  have hBridge1 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt2 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge6 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge8 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogH1 = N3.frac (43378174808080615042677546422229184957672737582273177103211197921858208631317584504669632187454905163) (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P01LogH2 = N3.frac (6076248868438001045934965064207845462180098393413936901791420484802521611872) (30297044274885656591532619444450374301372681591716335644501643422110545999985) := rfl
  have hInt19 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30297044274885656591532619444450374301372681591716335644501643422110545999985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16622930643697236652369 : Int) * (6076248868438001045934965064207845462180098393413936901791420484802521611872 : Int) * (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 : Int) = (101005063513888706552129017502248872491337300479512140508456053694035797843565782602407407207324768 : Int) * 4285286315580372674883921 * 30297044274885656591532619444450374301372681591716335644501643422110545999985 := rfl
  have hBridge23 : ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH2) = N3.frac (101005063513888706552129017502248872491337300479512140508456053694035797843565782602407407207324768) (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 + (101005063513888706552129017502248872491337300479512140508456053694035797843565782602407407207324768 : Int) * 3) * (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 : Int) = (43378174808080615042677546422229184957672737582273177103211197921858208631317584504669632187454905163 : Int) * 3 * 129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH2)) = N3.frac (43378174808080615042677546422229184957672737582273177103211197921858208631317584504669632187454905163) (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43378174808080615042677546422229184957672737582273177103211197921858208631317584504669632187454905163 : Int) * 129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 = (43378174808080615042677546422229184957672737582273177103211197921858208631317584504669632187454905163 : Int) * 129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH2)) = q11EdgeS004G017082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 1 4 q11EdgeS004G017082P01LogH2 q11EdgeS004G017082P01LogH1 q11EdgeS004G017082P01LogH2_exact hBridge32
theorem q11EdgeS004G017082P01LogH0_exact : hsum (q11EdgeS004G017082P01LogY ^ 2) 0 6 = q11EdgeS004G017082P01LogH0 := by
  have hBridge1 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt2 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge6 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge8 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P01LogH0 = N3.frac (557086262241607072969020360019421723989563638877933431338749704889662807699906706144783848753073836589175952506135041715267532) (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P01LogH1 = N3.frac (43378174808080615042677546422229184957672737582273177103211197921858208631317584504669632187454905163) (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185) := rfl
  have hInt19 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16622930643697236652369 : Int) * (43378174808080615042677546422229184957672737582273177103211197921858208631317584504669632187454905163 : Int) * (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 : Int) = (721072391284898753196274756272767611535570477448445599778855360356699572197646871965397859434102384609367198562998494281147 : Int) * 4285286315580372674883921 * 129831509233700179008376252214180808255544200845380994888108225604492518500422056166201674340742741185 := rfl
  have hBridge23 : ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH1) = N3.frac (721072391284898753196274756272767611535570477448445599778855360356699572197646871965397859434102384609367198562998494281147) (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 + (721072391284898753196274756272767611535570477448445599778855360356699572197646871965397859434102384609367198562998494281147 : Int) * 1) * (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 : Int) = (557086262241607072969020360019421723989563638877933431338749704889662807699906706144783848753073836589175952506135041715267532 : Int) * 1 * 556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH1)) = N3.frac (557086262241607072969020360019421723989563638877933431338749704889662807699906706144783848753073836589175952506135041715267532) (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (557086262241607072969020360019421723989563638877933431338749704889662807699906706144783848753073836589175952506135041715267532 : Int) * 556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 = (557086262241607072969020360019421723989563638877933431338749704889662807699906706144783848753073836589175952506135041715267532 : Int) * 556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P01LogY ^ 2) * q11EdgeS004G017082P01LogH1)) = q11EdgeS004G017082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 0 5 q11EdgeS004G017082P01LogH1 q11EdgeS004G017082P01LogH0 q11EdgeS004G017082P01LogH1_exact hBridge32
theorem q11EdgeS004G017082P01LogP0_exact : (q11EdgeS004G017082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P01LogP0 := by
  have hBridge1 : q11EdgeS004G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P01LogP1_exact : (q11EdgeS004G017082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P01LogP1 := by
  have hBridge1 : q11EdgeS004G017082P01LogP1 = N3.frac (16622930643697236652369) (4285286315580372674883921) := rfl
  have hBridge2 : q11EdgeS004G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt4 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge8 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge10 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16622930643697236652369 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 1 * 4285286315580372674883921 := rfl
  have hBridge15 : (q11EdgeS004G017082P01LogP0 * (q11EdgeS004G017082P01LogY ^ 2)) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16622930643697236652369 : Int) * 4285286315580372674883921 = (16622930643697236652369 : Int) * 4285286315580372674883921 := rfl
  have hBridge19 : (q11EdgeS004G017082P01LogP0 * (q11EdgeS004G017082P01LogY ^ 2)) = q11EdgeS004G017082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 0 q11EdgeS004G017082P01LogP0 q11EdgeS004G017082P01LogP1 q11EdgeS004G017082P01LogP0_exact hBridge19
theorem q11EdgeS004G017082P01LogP2_exact : (q11EdgeS004G017082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P01LogP2 := by
  have hBridge1 : q11EdgeS004G017082P01LogP2 = N3.frac (276321823185168626477660916235940729753312161) (18363678806500405387896854191434147465530824334241) := rfl
  have hBridge2 : q11EdgeS004G017082P01LogP1 = N3.frac (16622930643697236652369) (4285286315580372674883921) := rfl
  have hBridge3 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt4 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge8 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge10 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge9.trans hBridge8
  have hInt11 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18363678806500405387896854191434147465530824334241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16622930643697236652369 : Int) * (16622930643697236652369 : Int) * (18363678806500405387896854191434147465530824334241 : Int) = (276321823185168626477660916235940729753312161 : Int) * 4285286315580372674883921 * 4285286315580372674883921 := rfl
  have hBridge15 : (q11EdgeS004G017082P01LogP1 * (q11EdgeS004G017082P01LogY ^ 2)) = N3.frac (276321823185168626477660916235940729753312161) (18363678806500405387896854191434147465530824334241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18363678806500405387896854191434147465530824334241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18363678806500405387896854191434147465530824334241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276321823185168626477660916235940729753312161 : Int) * 18363678806500405387896854191434147465530824334241 = (276321823185168626477660916235940729753312161 : Int) * 18363678806500405387896854191434147465530824334241 := rfl
  have hBridge19 : (q11EdgeS004G017082P01LogP1 * (q11EdgeS004G017082P01LogY ^ 2)) = q11EdgeS004G017082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 1 q11EdgeS004G017082P01LogP1 q11EdgeS004G017082P01LogP2 q11EdgeS004G017082P01LogP1_exact hBridge19
theorem q11EdgeS004G017082P01LogP3_exact : (q11EdgeS004G017082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P01LogP3 := by
  have hBridge1 : q11EdgeS004G017082P01LogP3 = N3.frac (4593278502147029127171856501397925447745971186406147809325497159409) (78693621493209497640344466089481491691877095043419053622082190706780638961) := rfl
  have hBridge2 : q11EdgeS004G017082P01LogP2 = N3.frac (276321823185168626477660916235940729753312161) (18363678806500405387896854191434147465530824334241) := rfl
  have hBridge3 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt4 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge8 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge10 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge9.trans hBridge8
  have hInt11 : (18363678806500405387896854191434147465530824334241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78693621493209497640344466089481491691877095043419053622082190706780638961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (276321823185168626477660916235940729753312161 : Int) * (16622930643697236652369 : Int) * (78693621493209497640344466089481491691877095043419053622082190706780638961 : Int) = (4593278502147029127171856501397925447745971186406147809325497159409 : Int) * 18363678806500405387896854191434147465530824334241 * 4285286315580372674883921 := rfl
  have hBridge15 : (q11EdgeS004G017082P01LogP2 * (q11EdgeS004G017082P01LogY ^ 2)) = N3.frac (4593278502147029127171856501397925447745971186406147809325497159409) (78693621493209497640344466089481491691877095043419053622082190706780638961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78693621493209497640344466089481491691877095043419053622082190706780638961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78693621493209497640344466089481491691877095043419053622082190706780638961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4593278502147029127171856501397925447745971186406147809325497159409 : Int) * 78693621493209497640344466089481491691877095043419053622082190706780638961 = (4593278502147029127171856501397925447745971186406147809325497159409 : Int) * 78693621493209497640344466089481491691877095043419053622082190706780638961 := rfl
  have hBridge19 : (q11EdgeS004G017082P01LogP2 * (q11EdgeS004G017082P01LogY ^ 2)) = q11EdgeS004G017082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 2 q11EdgeS004G017082P01LogP2 q11EdgeS004G017082P01LogP3 q11EdgeS004G017082P01LogP2_exact hBridge19
theorem q11EdgeS004G017082P01LogP4_exact : (q11EdgeS004G017082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P01LogP4 := by
  have hBridge1 : q11EdgeS004G017082P01LogP4 = N3.frac (76353749968375593895714086531954388465551537622253655849940681670924434429289949910489921) (337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081) := rfl
  have hBridge2 : q11EdgeS004G017082P01LogP3 = N3.frac (4593278502147029127171856501397925447745971186406147809325497159409) (78693621493209497640344466089481491691877095043419053622082190706780638961) := rfl
  have hBridge3 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt4 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge8 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge10 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge9.trans hBridge8
  have hInt11 : (78693621493209497640344466089481491691877095043419053622082190706780638961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4593278502147029127171856501397925447745971186406147809325497159409 : Int) * (16622930643697236652369 : Int) * (337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081 : Int) = (76353749968375593895714086531954388465551537622253655849940681670924434429289949910489921 : Int) * 78693621493209497640344466089481491691877095043419053622082190706780638961 * 4285286315580372674883921 := rfl
  have hBridge15 : (q11EdgeS004G017082P01LogP3 * (q11EdgeS004G017082P01LogY ^ 2)) = N3.frac (76353749968375593895714086531954388465551537622253655849940681670924434429289949910489921) (337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76353749968375593895714086531954388465551537622253655849940681670924434429289949910489921 : Int) * 337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081 = (76353749968375593895714086531954388465551537622253655849940681670924434429289949910489921 : Int) * 337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081 := rfl
  have hBridge19 : (q11EdgeS004G017082P01LogP3 * (q11EdgeS004G017082P01LogY ^ 2)) = q11EdgeS004G017082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 3 q11EdgeS004G017082P01LogP3 q11EdgeS004G017082P01LogP4 q11EdgeS004G017082P01LogP3_exact hBridge19
theorem q11EdgeS004G017082P01LogP5_exact : (q11EdgeS004G017082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P01LogP5 := by
  have hBridge1 : q11EdgeS004G017082P01LogP5 = N3.frac (1269223090110507573726159274083468123692639071397447395315735864162102677507549355042060786650794886714755272849) (1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601) := rfl
  have hBridge2 : q11EdgeS004G017082P01LogP4 = N3.frac (76353749968375593895714086531954388465551537622253655849940681670924434429289949910489921) (337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081) := rfl
  have hBridge3 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt4 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge8 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge10 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge9.trans hBridge8
  have hInt11 : (337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76353749968375593895714086531954388465551537622253655849940681670924434429289949910489921 : Int) * (16622930643697236652369 : Int) * (1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601 : Int) = (1269223090110507573726159274083468123692639071397447395315735864162102677507549355042060786650794886714755272849 : Int) * 337224699308312153268509746010859242222192729468522064644436949622058489611485860171952400885046081 * 4285286315580372674883921 := rfl
  have hBridge15 : (q11EdgeS004G017082P01LogP4 * (q11EdgeS004G017082P01LogY ^ 2)) = N3.frac (1269223090110507573726159274083468123692639071397447395315735864162102677507549355042060786650794886714755272849) (1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1269223090110507573726159274083468123692639071397447395315735864162102677507549355042060786650794886714755272849 : Int) * 1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601 = (1269223090110507573726159274083468123692639071397447395315735864162102677507549355042060786650794886714755272849 : Int) * 1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601 := rfl
  have hBridge19 : (q11EdgeS004G017082P01LogP4 * (q11EdgeS004G017082P01LogY ^ 2)) = q11EdgeS004G017082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 4 q11EdgeS004G017082P01LogP4 q11EdgeS004G017082P01LogP5 q11EdgeS004G017082P01LogP4_exact hBridge19
theorem q11EdgeS004G017082P01LogP6_exact : (q11EdgeS004G017082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P01LogP6 := by
  have hBridge1 : q11EdgeS004G017082P01LogP6 = N3.frac (21098207398286055462034242618836965764829744788720670420402609357076024362968806827784974109320755156753825975513326570545327957229281) (6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521) := rfl
  have hBridge2 : q11EdgeS004G017082P01LogP5 = N3.frac (1269223090110507573726159274083468123692639071397447395315735864162102677507549355042060786650794886714755272849) (1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601) := rfl
  have hBridge3 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hInt4 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge8 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge10 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge9.trans hBridge8
  have hInt11 : (1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269223090110507573726159274083468123692639071397447395315735864162102677507549355042060786650794886714755272849 : Int) * (16622930643697236652369 : Int) * (6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521 : Int) = (21098207398286055462034242618836965764829744788720670420402609357076024362968806827784974109320755156753825975513326570545327957229281 : Int) * 1445104389221616036924218403280906380202670307533727235685638570205989891240802751357970002321142166765108013785901410963601 * 4285286315580372674883921 := rfl
  have hBridge15 : (q11EdgeS004G017082P01LogP5 * (q11EdgeS004G017082P01LogY ^ 2)) = N3.frac (21098207398286055462034242618836965764829744788720670420402609357076024362968806827784974109320755156753825975513326570545327957229281) (6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21098207398286055462034242618836965764829744788720670420402609357076024362968806827784974109320755156753825975513326570545327957229281 : Int) * 6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521 = (21098207398286055462034242618836965764829744788720670420402609357076024362968806827784974109320755156753825975513326570545327957229281 : Int) * 6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521 := rfl
  have hBridge19 : (q11EdgeS004G017082P01LogP5 * (q11EdgeS004G017082P01LogY ^ 2)) = q11EdgeS004G017082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01LogY ^ 2) 5 q11EdgeS004G017082P01LogP5 q11EdgeS004G017082P01LogP6 q11EdgeS004G017082P01LogP5_exact hBridge19
def q11EdgeS004G017082P01LogPositive : QI := ⟨((693554639865 : Rat) / 549755813888), ((346777319933 : Rat) / 274877906944)⟩
theorem q11EdgeS004G017082P01LogPositive_exact : logPos q11EdgeS004G017082P01LogArgument q11EdgeS004G017082P01LogK = q11EdgeS004G017082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P01LogArgument q11EdgeS004G017082P01LogK q11EdgeS004G017082P01LogDown q11EdgeS004G017082P01LogUp q11EdgeS004G017082P01LogY q11EdgeS004G017082P01LogH0 q11EdgeS004G017082P01LogP6 q11EdgeS004G017082P01LogPositive
    q11EdgeS004G017082P01LogDown_exact q11EdgeS004G017082P01LogUp_exact q11EdgeS004G017082P01LogY_exact q11EdgeS004G017082P01LogH0_exact q11EdgeS004G017082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P01LogDown = N3.frac (970581683063) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P01LogUp = N3.frac (121322710383) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G017082P01LogY = N3.frac (-128929944713) (2070093310839) := rfl
  have hBridge7 : q11EdgeS004G017082P01LogH0 = N3.frac (557086262241607072969020360019421723989563638877933431338749704889662807699906706144783848753073836589175952506135041715267532) (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385) := rfl
  have hBridge8 : q11EdgeS004G017082P01LogP6 = N3.frac (21098207398286055462034242618836965764829744788720670420402609357076024362968806827784974109320755156753825975513326570545327957229281) (6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (970581683063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 970581683062 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2070093310839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070093310838 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-128929944713 : Int) * 1 < (0 : Int) * 2070093310839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128929944712 rfl
  have hBridge16 : q11EdgeS004G017082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082P01LogY) = N3.frac (128929944713) (2070093310839) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-128929944713) (2070093310839))
  have hInt18 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-128929944713 : Int) * (557086262241607072969020360019421723989563638877933431338749704889662807699906706144783848753073836589175952506135041715267532 : Int) * (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 : Int) = (-71825100991182219366165551779075398480205585749527054658199381025969291561961322318504918993069163740249252050845104721661391588763958316 : Int) * 2070093310839 * 556365189850322174215824085263148956378028068400484985738970849529306108127709059272818450893639734204566585307572043220986385 := rfl
  have hBridge22 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0) = N3.frac (-71825100991182219366165551779075398480205585749527054658199381025969291561961322318504918993069163740249252050845104721661391588763958316) (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-71825100991182219366165551779075398480205585749527054658199381025969291561961322318504918993069163740249252050845104721661391588763958316 : Int) * (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 : Int) = (-143650201982364438732331103558150796960411171499054109316398762051938583123922644637009837986138327480498504101690209443322783177527916632 : Int) * 1 * 1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) = N3.frac (-143650201982364438732331103558150796960411171499054109316398762051938583123922644637009837986138327480498504101690209443322783177527916632) (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12819437996625473272799524275947590144794275544907400470224903668007101789260528863704011642405160358765371979994582015612392007695206634905729127240167647348119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128929944713 : Int) * (21098207398286055462034242618836965764829744788720670420402609357076024362968806827784974109320755156753825975513326570545327957229281 : Int) * (12819437996625473272799524275947590144794275544907400470224903668007101789260528863704011642405160358765371979994582015612392007695206634905729127240167647348119 : Int) = (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353 : Int) * 2070093310839 * 6192686063716523805074932010426970650924932059599469200845322768806917204245022814620099178494952552649960879454880629390443834455280790119431159521 := rfl
  have hBridge32 : ((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) = N3.frac (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353) (12819437996625473272799524275947590144794275544907400470224903668007101789260528863704011642405160358765371979994582015612392007695206634905729127240167647348119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2070093310839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-128929944713 : Int) * (-128929944713 : Int) * (4285286315580372674883921 : Int) = (16622930643697236652369 : Int) * 2070093310839 * 2070093310839 := rfl
  have hBridge37 : (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) = N3.frac (16622930643697236652369) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082P01LogY ^ 2) = (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogY) := pow_two q11EdgeS004G017082P01LogY
  have hBridge39 : (q11EdgeS004G017082P01LogY ^ 2) = N3.frac (16622930643697236652369) (4285286315580372674883921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4285286315580372674883921 - (16622930643697236652369 : Int) * 1) * (4285286315580372674883921 : Int) = (4268663384936675438231552 : Int) * 1 * 4285286315580372674883921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2)) = N3.frac (4268663384936675438231552) (4285286315580372674883921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12819437996625473272799524275947590144794275544907400470224903668007101789260528863704011642405160358765371979994582015612392007695206634905729127240167647348119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4285286315580372674883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12769710484152313867844934970810031972392539324234259343923087383848312367981795112296378867653477922086548488267109110183649909257123579373382821432131927932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4268663384936675438231552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353 : Int) * 4285286315580372674883921 * (12769710484152313867844934970810031972392539324234259343923087383848312367981795112296378867653477922086548488267109110183649909257123579373382821432131927932928 : Int) = (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353 : Int) * 12819437996625473272799524275947590144794275544907400470224903668007101789260528863704011642405160358765371979994582015612392007695206634905729127240167647348119 * (4268663384936675438231552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))) = N3.frac (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353) (12769710484152313867844934970810031972392539324234259343923087383848312367981795112296378867653477922086548488267109110183649909257123579373382821432131927932928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12769710484152313867844934970810031972392539324234259343923087383848312367981795112296378867653477922086548488267109110183649909257123579373382821432131927932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353 : Int) * (6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464 : Int) = (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353 : Int) * 1 * 12769710484152313867844934970810031972392539324234259343923087383848312367981795112296378867653477922086548488267109110183649909257123579373382821432131927932928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2)))) = N3.frac (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353) (6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G017082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((121322710383 : Int) * 1099511627776 - (970581683063 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G017082P01LogUp - q11EdgeS004G017082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (970581683063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (970581683063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (970581683063 : Int) = (1 : Int) * 1099511627776 * (970581683063 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082P01LogUp - q11EdgeS004G017082P01LogDown) / q11EdgeS004G017082P01LogDown) = N3.frac (1) (970581683063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2458169268199320419560149981880931154685563819915094923705194321390800130836495559117052932023294500001660583991418503710352607531996289029376193125685396127088640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-143650201982364438732331103558150796960411171499054109316398762051938583123922644637009837986138327480498504101690209443322783177527916632 : Int) * 6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464 - (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353 : Int) * 1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015) * (2458169268199320419560149981880931154685563819915094923705194321390800130836495559117052932023294500001660583991418503710352607531996289029376193125685396127088640 : Int) = (-306597178720439501900572325313870783106244300032454343334206564210835573652121791796993135783684434855029802417835674494247581517884948447382334042819292459407337 : Int) * 1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 * 6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) = N3.frac (-306597178720439501900572325313870783106244300032454343334206564210835573652121791796993135783684434855029802417835674494247581517884948447382334042819292459407337) (2458169268199320419560149981880931154685563819915094923705194321390800130836495559117052932023294500001660583991418503710352607531996289029376193125685396127088640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2458169268199320419560149981880931154685563819915094923705194321390800130836495559117052932023294500001660583991418503710352607531996289029376193125685396127088640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (234429289646083871799483297527402034252697355262288563128013069285469067653321796333031933977441263199010904692785120364222775223922375586450213730400600064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-306597178720439501900572325313870783106244300032454343334206564210835573652121791796993135783684434855029802417835674494247581517884948447382334042819292459407337 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2458169268199320419560149981880931154685563819915094923705194321390800130836495559117052932023294500001660583991418503710352607531996289029376193125685396127088640) * (234429289646083871799483297527402034252697355262288563128013069285469067653321796333031933977441263199010904692785120364222775223922375586450213730400600064000000000000000000000 : Int) = (295748616834877629712195886310695185611451175218664519618401643150646218145021431546107778689685951023311011229902493575365907075946820575363598859986188263936271940348827739751 : Int) * 2458169268199320419560149981880931154685563819915094923705194321390800130836495559117052932023294500001660583991418503710352607531996289029376193125685396127088640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) + ((q11EdgeS004G017082P01LogK : Rat) * L2.lo)) = N3.frac (295748616834877629712195886310695185611451175218664519618401643150646218145021431546107778689685951023311011229902493575365907075946820575363598859986188263936271940348827739751) (234429289646083871799483297527402034252697355262288563128013069285469067653321796333031933977441263199010904692785120364222775223922375586450213730400600064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-143650201982364438732331103558150796960411171499054109316398762051938583123922644637009837986138327480498504101690209443322783177527916632 : Int) * 6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464 + (2720190713404428701678926571359478328420172755467655903302802891608748296455409308849893624166861380343680431574156486535123027786024427994741353 : Int) * 1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015) * (819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880 : Int) = (-102199059573479135784574334634590163444261451078047153267061618038596676831298417686934955039505540145646397978190936620105089805796772134216979601336578836188509 : Int) * 1151727857892822228473252239207190651667419709789231919121695864930629766132394973946202840769381815626815196692380544087847711451991927015 * 6384855242076156933922467485405015986196269662117129671961543691924156183990897556148189433826738961043274244133554555091824954628561789686691410716065963966464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) = N3.frac (-102199059573479135784574334634590163444261451078047153267061618038596676831298417686934955039505540145646397978190936620105089805796772134216979601336578836188509) (819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (970581683063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-102199059573479135784574334634590163444261451078047153267061618038596676831298417686934955039505540145646397978190936620105089805796772134216979601336578836188509 : Int) * 970581683063 + (1 : Int) * 819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880) * (819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880 : Int) = (-102199059572634910336716532916073349214389894330621276697930855432416495364173427708614269843686239748507319087310207359658441177019130820644328934569996410342749 : Int) * 819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880 * 970581683063 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) + ((q11EdgeS004G017082P01LogUp - q11EdgeS004G017082P01LogDown) / q11EdgeS004G017082P01LogDown)) = N3.frac (-102199059572634910336716532916073349214389894330621276697930855432416495364173427708614269843686239748507319087310207359658441177019130820644328934569996410342749) (819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (78143096548694623933161099175800678084232451754096187709337689761823022551107265444343977992480421066336968230928373454740925074640791862150071243466866688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-102199059572634910336716532916073349214389894330621276697930855432416495364173427708614269843686239748507319087310207359658441177019130820644328934569996410342749 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880) * (78143096548694623933161099175800678084232451754096187709337689761823022551107265444343977992480421066336968230928373454740925074640791862150071243466866688000000000000000000000 : Int) = (98582872278373121434093926809415325348514721936073813399748367921089692617522933431080087915657681291260262175687599577843487832879718981081475030144439355751363285302591157043 : Int) * 819389756066440139853383327293643718228521273305031641235064773796933376945498519705684310674431500000553527997139501236784202510665429676458731041895132042362880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) + ((q11EdgeS004G017082P01LogUp - q11EdgeS004G017082P01LogDown) / q11EdgeS004G017082P01LogDown)) + ((q11EdgeS004G017082P01LogK : Rat) * L2.hi)) = N3.frac (98582872278373121434093926809415325348514721936073813399748367921089692617522933431080087915657681291260262175687599577843487832879718981081475030144439355751363285302591157043) (78143096548694623933161099175800678084232451754096187709337689761823022551107265444343977992480421066336968230928373454740925074640791862150071243466866688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (234429289646083871799483297527402034252697355262288563128013069285469067653321796333031933977441263199010904692785120364222775223922375586450213730400600064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1387109279730 : Int) * 234429289646083871799483297527402034252697355262288563128013069285469067653321796333031933977441263199010904692785120364222775223922375586450213730400600064000000000000000000000 ≤ (295748616834877629712195886310695185611451175218664519618401643150646218145021431546107778689685951023311011229902493575365907075946820575363598859986188263936271940348827739751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21873627674145537443573139417318262673004670571032701326520311137063176245038997694699727517931221669861240733541621772389282078347150520379011823325975541933561387044910923776 rfl
  have hInt115 : (295748616834877629712195886310695185611451175218664519618401643150646218145021431546107778689685951023311011229902493575365907075946820575363598859986188263936271940348827739751 : Int) * 1099511627776 < ((1387109279730 : Int)+1) * 234429289646083871799483297527402034252697355262288563128013069285469067653321796333031933977441263199010904692785120364222775223922375586450213730400600064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212555661971938334355910158110083771579692684691255861801492758148405891408282798638332206459510041529149663959243498591833493145575225066071201907074624522066438612955089076223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) + ((q11EdgeS004G017082P01LogK : Rat) * L2.lo))) = N3.frac (1387109279730) 1099511627776 := root129_rdn_cert (1387109279730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (78143096548694623933161099175800678084232451754096187709337689761823022551107265444343977992480421066336968230928373454740925074640791862150071243466866688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1387109279732 : Int)-1) * 78143096548694623933161099175800678084232451754096187709337689761823022551107265444343977992480421066336968230928373454740925074640791862150071243466866688000000000000000000000 < (98582872278373121434093926809415325348514721936073813399748367921089692617522933431080087915657681291260262175687599577843487832879718981081475030144439355751363285302591157043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17744776887722406162914174144983319231962323252630973142803297228361610792355193009131954705121453913510523635719023397204257047865195717550193482020692426175099790972176826367 rfl
  have hInt119 : (98582872278373121434093926809415325348514721936073813399748367921089692617522933431080087915657681291260262175687599577843487832879718981081475030144439355751363285302591157043 : Int) * 1099511627776 ≤ (1387109279732 : Int) * 78143096548694623933161099175800678084232451754096187709337689761823022551107265444343977992480421066336968230928373454740925074640791862150071243466866688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60398319660972217770246925030817358852270128501465214566534392533461411758752072435212023287358967152826444595209350057536668026775596144599877761446174261824900209027823173632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) + ((q11EdgeS004G017082P01LogUp - q11EdgeS004G017082P01LogDown) / q11EdgeS004G017082P01LogDown)) + ((q11EdgeS004G017082P01LogK : Rat) * L2.hi))) = N3.frac (1387109279732) 1099511627776 := root129_rup_cert (1387109279732 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082P01LogPositive.lo = N3.frac (693554639865) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G017082P01LogPositive.hi = N3.frac (346777319933) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1387109279730 : Int) * 549755813888 = (693554639865 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) + ((q11EdgeS004G017082P01LogK : Rat) * L2.lo))) = q11EdgeS004G017082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1387109279732 : Int) * 274877906944 = (346777319933 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082P01LogY * q11EdgeS004G017082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P01LogY) * q11EdgeS004G017082P01LogP6) / ((1 : Rat) - (q11EdgeS004G017082P01LogY ^ 2))))) + ((q11EdgeS004G017082P01LogUp - q11EdgeS004G017082P01LogDown) / q11EdgeS004G017082P01LogDown)) + ((q11EdgeS004G017082P01LogK : Rat) * L2.hi))) = q11EdgeS004G017082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082P01LogValue : QI := ⟨((693554639865 : Rat) / 549755813888), ((346777319933 : Rat) / 274877906944)⟩
theorem q11EdgeS004G017082P01LogValue_exact : logI q11EdgeS004G017082P01LogArgument = q11EdgeS004G017082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P01LogArgument q11EdgeS004G017082P01LogK q11EdgeS004G017082P01LogPositive q11EdgeS004G017082P01LogValue q11EdgeS004G017082P01LogK_exact q11EdgeS004G017082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P01LogArgument = N3.frac (111166458249860701671422398398240276747649) (31483391763239153777282151673842006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31483391763239153777282151673842006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31483391763239153777282151673842006249999 rfl
  have hInt7 : (0 : Int) * 31483391763239153777282151673842006250000 < (111166458249860701671422398398240276747649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111166458249860701671422398398240276747648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P01LogPositive.lo = N3.frac (693554639865) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G017082P01LogPositive.hi = N3.frac (346777319933) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G017082P01LogValue.lo = N3.frac (693554639865) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G017082P01LogValue.hi = N3.frac (346777319933) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (693554639865 : Int) * 549755813888 = (693554639865 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G017082P01LogPositive.lo = q11EdgeS004G017082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (346777319933 : Int) * 274877906944 = (346777319933 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G017082P01LogPositive.hi = q11EdgeS004G017082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P01AtanMagnitude : Rat := ((306279573448488705343 : Rat) / 131754624731250000000)
def q11EdgeS004G017082P01AtanReduced : Rat := ((131754624731250000000 : Rat) / 306279573448488705343)
def q11EdgeS004G017082P01AtanRatio : Rat := ((-42770323985988705343 : Rat) / 744313771628227410686)
def q11EdgeS004G017082P01AtanDown : Rat := ((-7897621665 : Rat) / 137438953472)
def q11EdgeS004G017082P01AtanUp : Rat := ((-63180973319 : Rat) / 1099511627776)
def q11EdgeS004G017082P01AtanIndex : Nat := 2
theorem q11EdgeS004G017082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P01AtanArgument = q11EdgeS004G017082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P01AtanArgument = N3.frac (306279573448488705343) (131754624731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131754624731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131754624731249999999 rfl
  have hInt5 : (0 : Int) * 131754624731250000000 ≤ (306279573448488705343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306279573448488705343 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P01AtanMagnitude = N3.frac (306279573448488705343) (131754624731250000000) := rfl
  have hInt8 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (306279573448488705343 : Int) * 131754624731250000000 = (306279573448488705343 : Int) * 131754624731250000000 := rfl
  have hBridge11 : q11EdgeS004G017082P01AtanArgument = q11EdgeS004G017082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P01AtanMagnitude = q11EdgeS004G017082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P01AtanMagnitude = N3.frac (306279573448488705343) (131754624731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131754624731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131754624731249999999 rfl
  have hInt5 : (1 : Int) * 131754624731250000000 < (306279573448488705343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174524948717238705342 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131754624731250000000 * (306279573448488705343 : Int) = (131754624731250000000 : Int) * 1 * (306279573448488705343 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P01AtanMagnitude) = N3.frac (131754624731250000000) (306279573448488705343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P01AtanReduced = N3.frac (131754624731250000000) (306279573448488705343) := rfl
  have hInt14 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131754624731250000000 : Int) * 306279573448488705343 = (131754624731250000000 : Int) * 306279573448488705343 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P01AtanMagnitude) = q11EdgeS004G017082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P01AtanIndex_exact : atIdx q11EdgeS004G017082P01AtanReduced = q11EdgeS004G017082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P01AtanReduced = N3.frac (131754624731250000000) (306279573448488705343) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (306279573448488705343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306279573448488705342 rfl
  have hInt12 : (1 : Int) * 306279573448488705343 ≤ (131754624731250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747757424401511294657 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (306279573448488705343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306279573448488705342 rfl
  have hInt24 : (3 : Int) * 306279573448488705343 ≤ (131754624731250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135198277504533883971 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (306279573448488705343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306279573448488705342 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (131754624731250000000 : Int) * 8 < (5 : Int) * 306279573448488705343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477360869392443526714 rfl
  have hBridge37 : q11EdgeS004G017082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G017082P01AtanIndex]
theorem q11EdgeS004G017082P01AtanRatio_exact : (q11EdgeS004G017082P01AtanReduced - (q11EdgeS004G017082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P01AtanReduced * ((q11EdgeS004G017082P01AtanIndex : Rat) / 4)) = q11EdgeS004G017082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P01AtanReduced = N3.frac (131754624731250000000) (306279573448488705343) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G017082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612559146896977410686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131754624731250000000 : Int) * 2 - (1 : Int) * 306279573448488705343) * (612559146896977410686 : Int) = (-42770323985988705343 : Int) * 306279573448488705343 * 2 := rfl
  have hBridge16 : (q11EdgeS004G017082P01AtanReduced - ((q11EdgeS004G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-42770323985988705343) (612559146896977410686) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131754624731250000000 : Int) * (1 : Int) * (306279573448488705343 : Int) = (65877312365625000000 : Int) * 306279573448488705343 * 2 := rfl
  have hBridge22 : (q11EdgeS004G017082P01AtanReduced * ((q11EdgeS004G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (65877312365625000000) (306279573448488705343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 306279573448488705343 + (65877312365625000000 : Int) * 1) * (306279573448488705343 : Int) = (372156885814113705343 : Int) * 1 * 306279573448488705343 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P01AtanReduced * ((q11EdgeS004G017082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (372156885814113705343) (306279573448488705343) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (612559146896977410686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (306279573448488705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (744313771628227410686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372156885814113705343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-42770323985988705343 : Int) * 306279573448488705343 * (744313771628227410686 : Int) = (-42770323985988705343 : Int) * 612559146896977410686 * (372156885814113705343 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P01AtanReduced - ((q11EdgeS004G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P01AtanReduced * ((q11EdgeS004G017082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-42770323985988705343) (744313771628227410686) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P01AtanRatio = N3.frac (-42770323985988705343) (744313771628227410686) := rfl
  have hInt35 : (744313771628227410686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (744313771628227410686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-42770323985988705343 : Int) * 744313771628227410686 = (-42770323985988705343 : Int) * 744313771628227410686 := rfl
  have hBridge38 : ((q11EdgeS004G017082P01AtanReduced - ((q11EdgeS004G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P01AtanReduced * ((q11EdgeS004G017082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P01AtanDown_exact : rdn q11EdgeS004G017082P01AtanRatio = q11EdgeS004G017082P01AtanDown := by
  have hBridge1 : q11EdgeS004G017082P01AtanRatio = N3.frac (-42770323985988705343) (744313771628227410686) := rfl
  have hInt2 : 0 < (744313771628227410686 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-63180973320 : Int) * 744313771628227410686 ≤ (-42770323985988705343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610270965012090490352 rfl
  have hInt4 : (-42770323985988705343 : Int) * 1099511627776 < ((-63180973320 : Int)+1) * 744313771628227410686 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134042806616136920333 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P01AtanRatio) = N3.frac (-63180973320) 1099511627776 := root129_rdn_cert (-63180973320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-63180973320 : Int) * 137438953472 = (-7897621665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P01AtanRatio) = q11EdgeS004G017082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P01AtanUp_exact : rup q11EdgeS004G017082P01AtanRatio = q11EdgeS004G017082P01AtanUp := by
  have hBridge1 : q11EdgeS004G017082P01AtanRatio = N3.frac (-42770323985988705343) (744313771628227410686) := rfl
  have hInt2 : 0 < (744313771628227410686 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-63180973319 : Int)-1) * 744313771628227410686 < (-42770323985988705343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610270965012090490351 rfl
  have hInt4 : (-42770323985988705343 : Int) * 1099511627776 ≤ (-63180973319 : Int) * 744313771628227410686 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134042806616136920334 rfl
  have hBridge5 : (rup q11EdgeS004G017082P01AtanRatio) = N3.frac (-63180973319) 1099511627776 := root129_rup_cert (-63180973319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P01AtanUp = N3.frac (-63180973319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-63180973319 : Int) * 1099511627776 = (-63180973319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P01AtanRatio) = q11EdgeS004G017082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P01AtanH0 : Rat := ((184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873 : Rat) / (77 * 2 ^ 370))
def q11EdgeS004G017082P01AtanH1 : Rat := ((9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317 : Rat) / (231 * 2 ^ 296))
def q11EdgeS004G017082P01AtanH2 : Rat := ((517758070991792202434186186042411102018160263254109274818611002597533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G017082P01AtanH3 : Rat := ((3914878386881209253858543477959824745320704391 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G017082P01AtanH4 : Rat := ((207222773394593093052599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G017082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P01AtanP1 : Rat := ((62372427963477372225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G017082P01AtanP2 : Rat := ((3890319770059174058799926939591201450625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G017082P01AtanP3 : Rat := ((242648689612907688834371405571426867100719006253783083890625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G017082P01AtanP4 : Rat := ((15134587913313264921644498064529350653716380323041681427311150928971104312890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G017082P01AtanP5 : Rat := ((943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G017082P01AtanP6 : Rat := ((58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G017082P01AtanH6_exact : hsum (-q11EdgeS004G017082P01AtanDown ^ 2) 6 0 = q11EdgeS004G017082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge8 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (-62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P01AtanH5_exact : hsum (-q11EdgeS004G017082P01AtanDown ^ 2) 5 1 = q11EdgeS004G017082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge8 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (-62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-62372427963477372225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH6)) = q11EdgeS004G017082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P01AtanDown ^ 2) 5 0 q11EdgeS004G017082P01AtanH6 q11EdgeS004G017082P01AtanH5 q11EdgeS004G017082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15ea5787b00b3d16 : q11EdgeS004G017082P01AtanH4 = N3.frac (207222773394593093052599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanH4_exact : hsum (-q11EdgeS004G017082P01AtanDown ^ 2) 4 2 = q11EdgeS004G017082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge8 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (-62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P01AtanH4 = N3.frac (207222773394593093052599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_15ea5787b00b3d16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-62372427963477372225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-62372427963477372225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH5) = N3.frac (-62372427963477372225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-62372427963477372225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207222773394593093052599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH5)) = N3.frac (207222773394593093052599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207222773394593093052599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207222773394593093052599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH5)) = q11EdgeS004G017082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P01AtanDown ^ 2) 4 1 q11EdgeS004G017082P01AtanH5 q11EdgeS004G017082P01AtanH4 q11EdgeS004G017082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3cc2bac206ad9fa5 : q11EdgeS004G017082P01AtanH3 = N3.frac (3914878386881209253858543477959824745320704391) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanH3_exact : hsum (-q11EdgeS004G017082P01AtanDown ^ 2) 3 3 = q11EdgeS004G017082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge8 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (-62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P01AtanH3 = N3.frac (3914878386881209253858543477959824745320704391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3cc2bac206ad9fa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P01AtanH4 = N3.frac (207222773394593093052599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_15ea5787b00b3d16
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-62372427963477372225 : Int) * (207222773394593093052599 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1436109722882917007391848289469554247406975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH4) = N3.frac (-1436109722882917007391848289469554247406975) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1436109722882917007391848289469554247406975 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3914878386881209253858543477959824745320704391 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH4)) = N3.frac (3914878386881209253858543477959824745320704391) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3914878386881209253858543477959824745320704391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3914878386881209253858543477959824745320704391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH4)) = q11EdgeS004G017082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P01AtanDown ^ 2) 3 2 q11EdgeS004G017082P01AtanH4 q11EdgeS004G017082P01AtanH3 q11EdgeS004G017082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_576739b81baa32f7 : q11EdgeS004G017082P01AtanH2 = N3.frac (517758070991792202434186186042411102018160263254109274818611002597533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanH2_exact : hsum (-q11EdgeS004G017082P01AtanDown ^ 2) 2 4 = q11EdgeS004G017082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge8 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (-62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P01AtanH2 = N3.frac (517758070991792202434186186042411102018160263254109274818611002597533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_576739b81baa32f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P01AtanH3 = N3.frac (3914878386881209253858543477959824745320704391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3cc2bac206ad9fa5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-62372427963477372225 : Int) * (3914878386881209253858543477959824745320704391 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-244180470171522722630770876543357689870953375959349088526698939975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH3) = N3.frac (-244180470171522722630770876543357689870953375959349088526698939975) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-244180470171522722630770876543357689870953375959349088526698939975 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517758070991792202434186186042411102018160263254109274818611002597533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH3)) = N3.frac (517758070991792202434186186042411102018160263254109274818611002597533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517758070991792202434186186042411102018160263254109274818611002597533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517758070991792202434186186042411102018160263254109274818611002597533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH3)) = q11EdgeS004G017082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P01AtanDown ^ 2) 2 3 q11EdgeS004G017082P01AtanH3 q11EdgeS004G017082P01AtanH2 q11EdgeS004G017082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74338b41976f0314 : q11EdgeS004G017082P01AtanH1 = N3.frac (9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanH1_exact : hsum (-q11EdgeS004G017082P01AtanDown ^ 2) 1 5 = q11EdgeS004G017082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge8 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (-62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P01AtanH1 = N3.frac (9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74338b41976f0314
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P01AtanH2 = N3.frac (517758070991792202434186186042411102018160263254109274818611002597533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_576739b81baa32f7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-62372427963477372225 : Int) * (517758070991792202434186186042411102018160263254109274818611002597533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-6458765597088912486590490187574732079830894933948231572526036907229425945946948821544185 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH2) = N3.frac (-6458765597088912486590490187574732079830894933948231572526036907229425945946948821544185) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-6458765597088912486590490187574732079830894933948231572526036907229425945946948821544185 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH2)) = N3.frac (9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH2)) = q11EdgeS004G017082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P01AtanDown ^ 2) 1 4 q11EdgeS004G017082P01AtanH2 q11EdgeS004G017082P01AtanH1 q11EdgeS004G017082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eb3dc74a83988972 : q11EdgeS004G017082P01AtanH0 = N3.frac (184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanH0_exact : hsum (-q11EdgeS004G017082P01AtanDown ^ 2) 0 6 = q11EdgeS004G017082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge8 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (-62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P01AtanH0 = N3.frac (184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eb3dc74a83988972
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P01AtanH1 = N3.frac (9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74338b41976f0314
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-62372427963477372225 : Int) * (9783859339318447552707123404907408203820698959715473511468847801796271727273217052042967317 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-203414353948811728733372059167106734383663997535467850377993308264415769068217386076322069922462525791572856775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH1) = N3.frac (-203414353948811728733372059167106734383663997535467850377993308264415769068217386076322069922462525791572856775) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-203414353948811728733372059167106734383663997535467850377993308264415769068217386076322069922462525791572856775 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH1)) = N3.frac (184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P01AtanDown ^ 2)) * q11EdgeS004G017082P01AtanH1)) = q11EdgeS004G017082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P01AtanDown ^ 2) 0 5 q11EdgeS004G017082P01AtanH1 q11EdgeS004G017082P01AtanH0 q11EdgeS004G017082P01AtanH1_exact hBridge33
theorem q11EdgeS004G017082P01AtanP0_exact : (q11EdgeS004G017082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_59669393777a595d : q11EdgeS004G017082P01AtanP1 = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanP1_exact : (q11EdgeS004G017082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P01AtanP1 = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_59669393777a595d
  have hBridge2 : q11EdgeS004G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge10 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (62372427963477372225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P01AtanP0 * (q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62372427963477372225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (62372427963477372225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P01AtanP0 * (q11EdgeS004G017082P01AtanDown ^ 2)) = q11EdgeS004G017082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01AtanDown ^ 2) 0 q11EdgeS004G017082P01AtanP0 q11EdgeS004G017082P01AtanP1 q11EdgeS004G017082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d1fedf0e1645ec5 : q11EdgeS004G017082P01AtanP2 = N3.frac (3890319770059174058799926939591201450625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanP2_exact : (q11EdgeS004G017082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P01AtanP2 = N3.frac (3890319770059174058799926939591201450625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6d1fedf0e1645ec5
  have hBridge2 : q11EdgeS004G017082P01AtanP1 = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_59669393777a595d
  have hBridge3 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge10 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62372427963477372225 : Int) * (62372427963477372225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3890319770059174058799926939591201450625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P01AtanP1 * (q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (3890319770059174058799926939591201450625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3890319770059174058799926939591201450625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3890319770059174058799926939591201450625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P01AtanP1 * (q11EdgeS004G017082P01AtanDown ^ 2)) = q11EdgeS004G017082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01AtanDown ^ 2) 1 q11EdgeS004G017082P01AtanP1 q11EdgeS004G017082P01AtanP2 q11EdgeS004G017082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a8c7f51bcf9fc6bb : q11EdgeS004G017082P01AtanP3 = N3.frac (242648689612907688834371405571426867100719006253783083890625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanP3_exact : (q11EdgeS004G017082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P01AtanP3 = N3.frac (242648689612907688834371405571426867100719006253783083890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a8c7f51bcf9fc6bb
  have hBridge2 : q11EdgeS004G017082P01AtanP2 = N3.frac (3890319770059174058799926939591201450625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6d1fedf0e1645ec5
  have hBridge3 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge10 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3890319770059174058799926939591201450625 : Int) * (62372427963477372225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (242648689612907688834371405571426867100719006253783083890625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P01AtanP2 * (q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (242648689612907688834371405571426867100719006253783083890625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242648689612907688834371405571426867100719006253783083890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (242648689612907688834371405571426867100719006253783083890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P01AtanP2 * (q11EdgeS004G017082P01AtanDown ^ 2)) = q11EdgeS004G017082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01AtanDown ^ 2) 2 q11EdgeS004G017082P01AtanP2 q11EdgeS004G017082P01AtanP3 q11EdgeS004G017082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34dc93808f8fc0ba : q11EdgeS004G017082P01AtanP4 = N3.frac (15134587913313264921644498064529350653716380323041681427311150928971104312890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanP4_exact : (q11EdgeS004G017082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P01AtanP4 = N3.frac (15134587913313264921644498064529350653716380323041681427311150928971104312890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_34dc93808f8fc0ba
  have hBridge2 : q11EdgeS004G017082P01AtanP3 = N3.frac (242648689612907688834371405571426867100719006253783083890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a8c7f51bcf9fc6bb
  have hBridge3 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge10 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (242648689612907688834371405571426867100719006253783083890625 : Int) * (62372427963477372225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (15134587913313264921644498064529350653716380323041681427311150928971104312890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P01AtanP3 * (q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (15134587913313264921644498064529350653716380323041681427311150928971104312890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15134587913313264921644498064529350653716380323041681427311150928971104312890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (15134587913313264921644498064529350653716380323041681427311150928971104312890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P01AtanP3 * (q11EdgeS004G017082P01AtanDown ^ 2)) = q11EdgeS004G017082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01AtanDown ^ 2) 3 q11EdgeS004G017082P01AtanP3 q11EdgeS004G017082P01AtanP4 q11EdgeS004G017082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2cceaf4788816938 : q11EdgeS004G017082P01AtanP5 = N3.frac (943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanP5_exact : (q11EdgeS004G017082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P01AtanP5 = N3.frac (943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2cceaf4788816938
  have hBridge2 : q11EdgeS004G017082P01AtanP4 = N3.frac (15134587913313264921644498064529350653716380323041681427311150928971104312890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_34dc93808f8fc0ba
  have hBridge3 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge10 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15134587913313264921644498064529350653716380323041681427311150928971104312890625 : Int) * (62372427963477372225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P01AtanP4 * (q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P01AtanP4 * (q11EdgeS004G017082P01AtanDown ^ 2)) = q11EdgeS004G017082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01AtanDown ^ 2) 4 q11EdgeS004G017082P01AtanP4 q11EdgeS004G017082P01AtanP5 q11EdgeS004G017082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_217aadbb23b0a32b : q11EdgeS004G017082P01AtanP6 = N3.frac (58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanP6_exact : (q11EdgeS004G017082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P01AtanP6 = N3.frac (58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_217aadbb23b0a32b
  have hBridge2 : q11EdgeS004G017082P01AtanP5 = N3.frac (943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2cceaf4788816938
  have hBridge3 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7897621665 : Int) * (-7897621665 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (62372427963477372225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P01AtanDown ^ 2) = (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanDown) := pow_two q11EdgeS004G017082P01AtanDown
  have hBridge10 : (q11EdgeS004G017082P01AtanDown ^ 2) = N3.frac (62372427963477372225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (943980994380046936884242755422809733848164459631397736865116408334567433350602873137098568837890625 : Int) * (62372427963477372225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P01AtanP5 * (q11EdgeS004G017082P01AtanDown ^ 2)) = N3.frac (58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P01AtanP5 * (q11EdgeS004G017082P01AtanDown ^ 2)) = q11EdgeS004G017082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P01AtanDown ^ 2) 5 q11EdgeS004G017082P01AtanP5 q11EdgeS004G017082P01AtanP6 q11EdgeS004G017082P01AtanP5_exact hBridge19
def q11EdgeS004G017082P01AtanSeries : QI := ⟨((-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765 : Rat) / (1001 * 2 ^ 481)), ((-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS004G017082P01AtanShifted : QI := ⟨((1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239 : Rat) / (477313995361328125 * 2 ^ 481)), ((242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS004G017082P01AtanPositive : QI := ⟨((694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403 : Rat) / (95462799072265625 * 2 ^ 481)), ((3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G017082P01AtanValue : QI := ⟨((320108614781 : Rat) / 274877906944), ((640217229563 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_23244fab26d1cf9d : q11EdgeS004G017082P01AtanSeries.lo = N3.frac (-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80690e2881af2976 : q11EdgeS004G017082P01AtanSeries.hi = N3.frac (-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanSeries_exact : atser q11EdgeS004G017082P01AtanRatio = q11EdgeS004G017082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P01AtanRatio q11EdgeS004G017082P01AtanDown q11EdgeS004G017082P01AtanUp q11EdgeS004G017082P01AtanH0 q11EdgeS004G017082P01AtanP6 q11EdgeS004G017082P01AtanSeries
    q11EdgeS004G017082P01AtanDown_exact q11EdgeS004G017082P01AtanUp_exact q11EdgeS004G017082P01AtanH0_exact q11EdgeS004G017082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P01AtanDown = N3.frac (-7897621665) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G017082P01AtanUp = N3.frac (-63180973319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P01AtanH0 = N3.frac (184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eb3dc74a83988972
  have hBridge7 : q11EdgeS004G017082P01AtanP6 = N3.frac (58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_217aadbb23b0a32b
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7897621665 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7897621664 rfl
  have hBridge11 : q11EdgeS004G017082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-7897621665 : Int) * (184974471212602390623896394036478539200134153618787737315150485215107201443168429164149416554719780170870436130873 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (-1460858391320567461222077028257869711494531262526176185256461404770092819415086252410804273479664593881503758295181380163545 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanH0) = N3.frac (-1460858391320567461222077028257869711494531262526176185256461404770092819415086252410804273479664593881503758295181380163545) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G017082P01AtanDown) = N3.frac (7897621665) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7897621665) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7897621665 : Int) * (58878386570861215723016154434278693263096158036534932955880865643964365184156962427435624806312579106536006386962890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (464999221382278595002331020405145226562517762687602148041687213668727146966369741227506580863145653513805107144256498551025390625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G017082P01AtanDown) * q11EdgeS004G017082P01AtanP6) = N3.frac (464999221382278595002331020405145226562517762687602148041687213668727146966369741227506580863145653513805107144256498551025390625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (464999221382278595002331020405145226562517762687602148041687213668727146966369741227506580863145653513805107144256498551025390625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (464999221382278595002331020405145226562517762687602148041687213668727146966369741227506580863145653513805107144256498551025390625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G017082P01AtanDown) * q11EdgeS004G017082P01AtanP6) / (13 : Rat)) = N3.frac (464999221382278595002331020405145226562517762687602148041687213668727146966369741227506580863145653513805107144256498551025390625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-1460858391320567461222077028257869711494531262526176185256461404770092819415086252410804273479664593881503758295181380163545 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (464999221382278595002331020405145226562517762687602148041687213668727146966369741227506580863145653513805107144256498551025390625 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanH0) - (((-q11EdgeS004G017082P01AtanDown) * q11EdgeS004G017082P01AtanP6) / (13 : Rat))) = N3.frac (-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-1460858391320567461222077028257869711494531262526176185256461404770092819415086252410804273479664593881503758295181380163545 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (464999221382278595002331020405145226562517762687602148041687213668727146966369741227506580863145653513805107144256498551025390625 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-358732852576337996402776085466870768560039188211477072441398857070803781676323333643125287696763279227548919135492008329528515867750619532648362515 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanH0) + (((-q11EdgeS004G017082P01AtanDown) * q11EdgeS004G017082P01AtanP6) / (13 : Rat))) = N3.frac (-358732852576337996402776085466870768560039188211477072441398857070803781676323333643125287696763279227548919135492008329528515867750619532648362515) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-63180973319 : Int) * 137438953472 - (-7897621665 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G017082P01AtanUp - q11EdgeS004G017082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-358732852576337996402776085466870768560039188211477072441398857070803781676323333643125287696763279227548919135492008329528515867750619532648362515 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanH0) + (((-q11EdgeS004G017082P01AtanDown) * q11EdgeS004G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P01AtanUp - q11EdgeS004G017082P01AtanDown)) = N3.frac (-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G017082P01AtanSeries.lo = N3.frac (-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_23244fab26d1cf9d
  have hBridge53 : q11EdgeS004G017082P01AtanSeries.hi = N3.frac (-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_80690e2881af2976
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanH0) - (((-q11EdgeS004G017082P01AtanDown) * q11EdgeS004G017082P01AtanP6) / (13 : Rat))) = q11EdgeS004G017082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G017082P01AtanDown * q11EdgeS004G017082P01AtanH0) + (((-q11EdgeS004G017082P01AtanDown) * q11EdgeS004G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P01AtanUp - q11EdgeS004G017082P01AtanDown)) = q11EdgeS004G017082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_656723a414013c92 : q11EdgeS004G017082P01AtanShifted.lo = N3.frac (1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7130f5b8f17dbfc : q11EdgeS004G017082P01AtanShifted.hi = N3.frac (242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanShifted_exact : atanS q11EdgeS004G017082P01AtanReduced = q11EdgeS004G017082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P01AtanReduced q11EdgeS004G017082P01AtanRatio q11EdgeS004G017082P01AtanIndex q11EdgeS004G017082P01AtanSeries q11EdgeS004G017082P01AtanShifted
    q11EdgeS004G017082P01AtanIndex_exact q11EdgeS004G017082P01AtanRatio_exact q11EdgeS004G017082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P01AtanSeries.lo = N3.frac (-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_23244fab26d1cf9d
  have hBridge9 : q11EdgeS004G017082P01AtanSeries.hi = N3.frac (-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_80690e2881af2976
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-358732852576338068012656178337774398919016330603841963069134310961534580096154238627105920517703428263562372059922649455515016083251396390558518765 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G017082P01AtanSeries.lo) = N3.frac (1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-358732852570653890441683097205621759718665027751414611487898815052508690353043490460300980499501425776263940001692607672279512398129774718349586963 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G017082P01AtanSeries.hi) = N3.frac (242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P01AtanShifted.lo = N3.frac (1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_656723a414013c92
  have hBridge21 : q11EdgeS004G017082P01AtanShifted.hi = N3.frac (242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7130f5b8f17dbfc
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G017082P01AtanSeries.lo) = q11EdgeS004G017082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G017082P01AtanSeries.hi) = q11EdgeS004G017082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5cbeadf61ce8fedb : q11EdgeS004G017082P01AtanPositive.lo = N3.frac (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_285c11fadf1bbfdc : q11EdgeS004G017082P01AtanPositive.hi = N3.frac (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P01AtanPositive_exact : atanP q11EdgeS004G017082P01AtanMagnitude = q11EdgeS004G017082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P01AtanMagnitude q11EdgeS004G017082P01AtanReduced q11EdgeS004G017082P01AtanShifted q11EdgeS004G017082P01AtanPositive
    q11EdgeS004G017082P01AtanReduced_exact q11EdgeS004G017082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P01AtanMagnitude = N3.frac (306279573448488705343) (131754624731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131754624731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131754624731249999999 rfl
  have hInt7 : (1 : Int) * 131754624731250000000 < (306279573448488705343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174524948717238705342 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P01AtanShifted.lo = N3.frac (1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_656723a414013c92
  have hBridge24 : q11EdgeS004G017082P01AtanShifted.hi = N3.frac (242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7130f5b8f17dbfc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) - (242132609600385910402687349908876635661980163262254096877484183626864777143452743508775774457490119527412620387152964887645343491701432110375849624676354385971293 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P01AtanShifted.hi) = N3.frac (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1210663047999219124930791895127590663676923683272523998426773244818016263767528657614996781604791842688075482117762527652158050427587762372231030612533757504968239 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P01AtanShifted.lo) = N3.frac (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P01AtanPositive.lo = N3.frac (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5cbeadf61ce8fedb
  have hBridge46 : q11EdgeS004G017082P01AtanPositive.hi = N3.frac (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_285c11fadf1bbfdc
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P01AtanShifted.hi) = q11EdgeS004G017082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P01AtanShifted.lo) = q11EdgeS004G017082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P01AtanValue_exact : atanI q11EdgeS004G017082P01AtanArgument = q11EdgeS004G017082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P01AtanArgument q11EdgeS004G017082P01AtanMagnitude q11EdgeS004G017082P01AtanPositive q11EdgeS004G017082P01AtanValue
    q11EdgeS004G017082P01AtanMagnitude_exact q11EdgeS004G017082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P01AtanArgument = N3.frac (306279573448488705343) (131754624731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131754624731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131754624731249999999 rfl
  have hInt7 : (0 : Int) * 131754624731250000000 ≤ (306279573448488705343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306279573448488705343 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P01AtanPositive.lo = N3.frac (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5cbeadf61ce8fedb
  have hBridge10 : q11EdgeS004G017082P01AtanPositive.hi = N3.frac (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_285c11fadf1bbfdc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1280434459124 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40720594004045101016980500129896669068218891371863774838015545167311062255842766921699938548935382065428961042627106514945854324255769568406760502596420635721728 rfl
  have hInt13 : (694096101941680236244941757777081841720677647466966289683409844900641236966591634352379287868664293037148475028090227481679514010745579642754431401606972540778403 : Int) * 1099511627776 < ((1280434459124 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 555301115221859024885763569355378498788826614305862231099563822772637422271475307445904585904524445954855073314925999701168842875559517752988439497403579364278271 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P01AtanPositive.lo) = N3.frac (1280434459124) 1099511627776 := root129_rdn_cert (1280434459124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1280434459126 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 203640533881023627209453125596108695095858742506636652188193693409508780305831436240043927167018291680417147722571182429326355382637690656621473191273239880400895 rfl
  have hInt17 : (3470480509711111608322254186032849326383933972110709813574123035461456956931132715889277242139163171993920108069789929894973337943586124048823241948878259311815121 : Int) * 1099511627776 ≤ (1280434459126 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2776468012248497002304267221830267144189368785881993377499703146290233642330758935597978695100280848421003024065194348651247130616438745950354526808726760119599104 rfl
  have hBridge18 : (rup q11EdgeS004G017082P01AtanPositive.hi) = N3.frac (1280434459126) 1099511627776 := root129_rup_cert (1280434459126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P01AtanValue.lo = N3.frac (320108614781) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G017082P01AtanValue.hi = N3.frac (640217229563) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280434459124 : Int) * 274877906944 = (320108614781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P01AtanPositive.lo) = q11EdgeS004G017082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1280434459126 : Int) * 549755813888 = (640217229563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P01AtanPositive.hi) = q11EdgeS004G017082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P01 : EV := ⟨⟨((250044685675 : Rat) / 1099511627776), ((250044685679 : Rat) / 1099511627776)⟩, ⟨((693554639865 : Rat) / 1099511627776), ((346777319933 : Rat) / 549755813888)⟩, ⟨((320108614781 : Rat) / 274877906944), ((640217229563 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G017082P01AtU_exact : edge q11EdgeS004G017082P01U q11EdgeS004G017082Y = q11EdgeS004G017082P01 := by
  refine q11Edge082_exact q11EdgeS004G017082P01U q11EdgeS004G017082Y q11EdgeS004G017082P01LogArgument q11EdgeS004G017082P01AtanArgument q11EdgeS004G017082P01LogValue q11EdgeS004G017082P01AtanValue q11EdgeS004G017082P01
    q11EdgeS004G017082P01LogArgument_exact q11EdgeS004G017082P01AtanArgument_exact q11EdgeS004G017082P01LogValue_exact q11EdgeS004G017082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P01U = N3.frac (306279573448488705343) (177435598917576722500) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (177435598917576722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177435598917576722499 rfl
  have hInt18 : (0 : Int) * 177435598917576722500 ≤ (306279573448488705343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306279573448488705343 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P01LogValue.lo = N3.frac (693554639865) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G017082P01LogValue.hi = N3.frac (346777319933) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (693554639865 : Int) * (1099511627776 : Int) = (693554639865 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.lo) = N3.frac (693554639865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (346777319933 : Int) * (549755813888 : Int) = (346777319933 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.hi) = N3.frac (346777319933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P01AtanValue.lo = N3.frac (320108614781) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G017082P01AtanValue.hi = N3.frac (640217229563) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((693554639865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-405956987911 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.lo) - (1 : Rat)) = N3.frac (-405956987911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (306279573448488705343 : Int) * (-405956987911 : Int) * (195092504191274245813342044160000 : Int) = (-124336333095814365936148292108473 : Int) * 177435598917576722500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.lo) - (1 : Rat))) = N3.frac (-124336333095814365936148292108473) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (609664075597732018166693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (320108614781 : Int) * (609664075597732018166693888 : Int) = (527197380171386523782578125 : Int) * 70974239567030689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P01AtanValue.lo) = N3.frac (527197380171386523782578125) (609664075597732018166693888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (609664075597732018166693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-124336333095814365936148292108473 : Int) * 609664075597732018166693888 + (527197380171386523782578125 : Int) * 195092504191274245813342044160000) * (195092504191274245813342044160000 : Int) = (44366828559029321674276707891527 : Int) * 195092504191274245813342044160000 * 609664075597732018166693888 := rfl
  have hBridge57 : ((q11EdgeS004G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P01AtanValue.lo)) = N3.frac (44366828559029321674276707891527) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((346777319933 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-202978493955 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.hi) - (1 : Rat)) = N3.frac (-202978493955) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (19509250419127424581334204416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (306279573448488705343 : Int) * (-202978493955 : Int) * (19509250419127424581334204416000 : Int) = (-12433633309550808636269980340313 : Int) * 177435598917576722500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.hi) - (1 : Rat))) = N3.frac (-12433633309550808636269980340313) (19509250419127424581334204416000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (640217229563 : Int) * (1219328151195464036333387776 : Int) = (1054394760344419980374296875 : Int) * 70974239567030689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P01AtanValue.hi) = N3.frac (1054394760344419980374296875) (1219328151195464036333387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19509250419127424581334204416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (19509250419127424581334204416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12433633309550808636269980340313 : Int) * 1219328151195464036333387776 + (1054394760344419980374296875 : Int) * 19509250419127424581334204416000) * (19509250419127424581334204416000 : Int) = (4436682855959911049718769659687 : Int) * 19509250419127424581334204416000 * 1219328151195464036333387776 := rfl
  have hBridge77 : ((q11EdgeS004G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P01AtanValue.hi)) = N3.frac (4436682855959911049718769659687) (19509250419127424581334204416000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (195092504191274245813342044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (250044685675 : Int) * 195092504191274245813342044160000 ≤ (44366828559029321674276707891527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141265104477304608006147200253952 rfl
  have hInt80 : (44366828559029321674276707891527 : Int) * 1099511627776 < ((250044685675 : Int)+1) * 195092504191274245813342044160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53827399713969637807194843906047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P01AtanValue.lo))) = N3.frac (250044685675) 1099511627776 := root129_rdn_cert (250044685675 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19509250419127424581334204416000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((250044685679 : Int)-1) * 19509250419127424581334204416000 < (4436682855959911049718769659687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18247702807091406473535382618111 rfl
  have hInt84 : (4436682855959911049718769659687 : Int) * 1099511627776 ≤ (250044685679 : Int) * 19509250419127424581334204416000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1261547612036018107798821797888 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P01AtanValue.hi))) = N3.frac (250044685679) 1099511627776 := root129_rup_cert (250044685679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P01.g.lo = N3.frac (250044685675) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250044685675 : Int) * 1099511627776 = (250044685675 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P01AtanValue.lo))) = q11EdgeS004G017082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P01.g.hi = N3.frac (250044685679) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (250044685679 : Int) * 1099511627776 = (250044685679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P01AtanValue.hi))) = q11EdgeS004G017082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P01.l.lo = N3.frac (693554639865) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (693554639865 : Int) * 1099511627776 = (693554639865 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.lo) = q11EdgeS004G017082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P01.l.hi = N3.frac (346777319933) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (346777319933 : Int) * 549755813888 = (346777319933 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P01LogValue.hi) = q11EdgeS004G017082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P01.a.lo = N3.frac (320108614781) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (320108614781 : Int) * 274877906944 = (320108614781 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G017082P01AtanValue.lo = q11EdgeS004G017082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P01.a.hi = N3.frac (640217229563) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (640217229563 : Int) * 549755813888 = (640217229563 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G017082P01AtanValue.hi = q11EdgeS004G017082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P01_exact : edge (q11EdgeS004G017082X - pinnedEdge 1) q11EdgeS004G017082Y = q11EdgeS004G017082P01 := by
  rw [q11EdgeS004G017082P01U_exact]
  exact q11EdgeS004G017082P01AtU_exact

end Li2Lean.P0.Q11Data
end
