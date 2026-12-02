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
def q11EdgeS004G017082F00U : Rat := ((923071445002736675061 : Rat) / 354871197835153445000)
def q11EdgeS004G017082F00LogArgument : Rat := ((921498017131730374745019205680389499353721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082F00AtanArgument : Rat := ((307690481667578891687 : Rat) / 87836416487500000000)
theorem q11EdgeS004G017082F00U_exact : q11EdgeS004G017082X + frequencyEdge 0 = q11EdgeS004G017082F00U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 2 + (1 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (923071445002736675061 : Int) * 354871197835153445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G017082X + frequencyEdge 0) = N3.frac (923071445002736675061) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082F00U = N3.frac (923071445002736675061) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (923071445002736675061 : Int) * 354871197835153445000 = (923071445002736675061 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X + frequencyEdge 0) = q11EdgeS004G017082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082F00LogArgument_exact : q11EdgeS004G017082F00U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082F00LogArgument := by
  have hBridge1 : q11EdgeS004G017082F00U = N3.frac (923071445002736675061) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923071445002736675061 : Int) * (923071445002736675061 : Int) * (125933567052956615109128606695368025000000 : Int) = (852060892579440318206112955680389499353721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082F00U * q11EdgeS004G017082F00U) = N3.frac (852060892579440318206112955680389499353721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00U ^ 2) = (q11EdgeS004G017082F00U * q11EdgeS004G017082F00U) := pow_two q11EdgeS004G017082F00U
  have hBridge8 : (q11EdgeS004G017082F00U ^ 2) = N3.frac (852060892579440318206112955680389499353721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((852060892579440318206112955680389499353721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (921498017131730374745019205680389499353721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082F00U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (921498017131730374745019205680389499353721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082F00LogArgument = N3.frac (921498017131730374745019205680389499353721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (921498017131730374745019205680389499353721 : Int) * 125933567052956615109128606695368025000000 = (921498017131730374745019205680389499353721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082F00U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082F00AtanArgument_exact : q11EdgeS004G017082F00U / q11EdgeS004G017082Y = q11EdgeS004G017082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G017082F00U = N3.frac (923071445002736675061) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (923071445002736675061 : Int) * 70974239567030689 * (87836416487500000000 : Int) = (307690481667578891687 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082F00U / q11EdgeS004G017082Y) = N3.frac (307690481667578891687) (87836416487500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082F00AtanArgument = N3.frac (307690481667578891687) (87836416487500000000) := rfl
  have hInt10 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307690481667578891687 : Int) * 87836416487500000000 = (307690481667578891687 : Int) * 87836416487500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082F00U / q11EdgeS004G017082Y) = q11EdgeS004G017082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082F00LogK : Int := 3
def q11EdgeS004G017082F00LogDown : Rat := ((1005686776487 : Rat) / 1099511627776)
def q11EdgeS004G017082F00LogUp : Rat := ((125710847061 : Rat) / 137438953472)
def q11EdgeS004G017082F00LogY : Rat := ((-93824851289 : Rat) / 2105198404263)
theorem q11EdgeS004G017082F00LogK_exact : logRed q11EdgeS004G017082F00LogArgument = q11EdgeS004G017082F00LogK := by
  have hBridge1 : q11EdgeS004G017082F00LogArgument = N3.frac (921498017131730374745019205680389499353721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (60617411871292570328717550876361404996681 : Int) * 921498017131730374745019205680389499353721 + (-443557870631617968328980592557705674420066 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082F00LogArgument.num = (921498017131730374745019205680389499353721 : Int) ∧ q11EdgeS004G017082F00LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (60617411871292570328717550876361404996681) (-443557870631617968328980592557705674420066) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 921498017131730374745019205680389499353721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (921498017131730374745019205680389499353721 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 921498017131730374745019205680389499353721 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1007468536423652920873028853562944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (921498017131730374745019205680389499353721 : Int) * 1 * (1007468536423652920873028853562944200000000 : Int) = (921498017131730374745019205680389499353721 : Int) * 125933567052956615109128606695368025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082F00LogArgument / pow2z (3 : Int)) = N3.frac (921498017131730374745019205680389499353721) (1007468536423652920873028853562944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1007468536423652920873028853562944200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007468536423652920873028853562944199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (921498017131730374745019205680389499353721 : Int) * 3 ≤ (4 : Int) * 1007468536423652920873028853562944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265380094299420559257057797210608301938837 rfl
  have hBridge42 : (q11EdgeS004G017082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1007468536423652920873028853562944200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007468536423652920873028853562944199999999 rfl
  have hInt45 : (2 : Int) * 1007468536423652920873028853562944200000000 ≤ (921498017131730374745019205680389499353721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749556978547885282488999909915280098061163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G017082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 921498017131730374745019205680389499353721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G017082F00LogDown_exact : rdn (q11EdgeS004G017082F00LogArgument / pow2z q11EdgeS004G017082F00LogK) = q11EdgeS004G017082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogArgument = N3.frac (921498017131730374745019205680389499353721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468536423652920873028853562944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (921498017131730374745019205680389499353721 : Int) * 1 * (1007468536423652920873028853562944200000000 : Int) = (921498017131730374745019205680389499353721 : Int) * 125933567052956615109128606695368025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F00LogArgument / pow2z q11EdgeS004G017082F00LogK) = N3.frac (921498017131730374745019205680389499353721) (1007468536423652920873028853562944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1007468536423652920873028853562944200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1005686776487 : Int) * 1007468536423652920873028853562944200000000 ≤ (921498017131730374745019205680389499353721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 885945581340082226169086785054451312554496 rfl
  have hInt18 : (921498017131730374745019205680389499353721 : Int) * 1099511627776 < ((1005686776487 : Int)+1) * 1007468536423652920873028853562944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121522955083570694703942068508492887445503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082F00LogArgument / pow2z q11EdgeS004G017082F00LogK)) = N3.frac (1005686776487) 1099511627776 := root129_rdn_cert (1005686776487 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F00LogDown = N3.frac (1005686776487) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1005686776487 : Int) * 1099511627776 = (1005686776487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082F00LogArgument / pow2z q11EdgeS004G017082F00LogK)) = q11EdgeS004G017082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F00LogUp_exact : rup (q11EdgeS004G017082F00LogArgument / pow2z q11EdgeS004G017082F00LogK) = q11EdgeS004G017082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogArgument = N3.frac (921498017131730374745019205680389499353721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468536423652920873028853562944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (921498017131730374745019205680389499353721 : Int) * 1 * (1007468536423652920873028853562944200000000 : Int) = (921498017131730374745019205680389499353721 : Int) * 125933567052956615109128606695368025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F00LogArgument / pow2z q11EdgeS004G017082F00LogK) = N3.frac (921498017131730374745019205680389499353721) (1007468536423652920873028853562944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1007468536423652920873028853562944200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1005686776488 : Int)-1) * 1007468536423652920873028853562944200000000 < (921498017131730374745019205680389499353721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 885945581340082226169086785054451312554495 rfl
  have hInt18 : (921498017131730374745019205680389499353721 : Int) * 1099511627776 ≤ (1005686776488 : Int) * 1007468536423652920873028853562944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121522955083570694703942068508492887445504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082F00LogArgument / pow2z q11EdgeS004G017082F00LogK)) = N3.frac (1005686776488) 1099511627776 := root129_rup_cert (1005686776488 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F00LogUp = N3.frac (125710847061) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1005686776488 : Int) * 137438953472 = (125710847061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082F00LogArgument / pow2z q11EdgeS004G017082F00LogK)) = q11EdgeS004G017082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F00LogY_exact : logCoordinate q11EdgeS004G017082F00LogDown = q11EdgeS004G017082F00LogY := by
  have hBridge1 : q11EdgeS004G017082F00LogDown = N3.frac (1005686776487) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1005686776487 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-93824851289 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082F00LogDown - (1 : Rat)) = N3.frac (-93824851289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1005686776487 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2105198404263 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082F00LogDown + (1 : Rat)) = N3.frac (2105198404263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-93824851289 : Int) * 1099511627776 * (2105198404263 : Int) = (-93824851289 : Int) * 1099511627776 * (2105198404263 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082F00LogDown - (1 : Rat)) / (q11EdgeS004G017082F00LogDown + (1 : Rat))) = N3.frac (-93824851289) (2105198404263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082F00LogDown = ((q11EdgeS004G017082F00LogDown - (1 : Rat)) / (q11EdgeS004G017082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082F00LogDown = N3.frac (-93824851289) (2105198404263) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt23 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-93824851289 : Int) * 2105198404263 = (-93824851289 : Int) * 2105198404263 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082F00LogDown = q11EdgeS004G017082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082F00LogH0 : Rat := ((658686630279805118857052382463886374751562581231111995050989377387847759107793971791487072207552724840066167171016450275823948 : Rat) / 658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865)
def q11EdgeS004G017082F00LogH1 : Rat := ((49568040132130104856446379424976804171158154949178776250984393480946162301191616028192214903834770123 : Rat) / 148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585)
def q11EdgeS004G017082F00LogH2 : Rat := ((6712211170461134764743555100006958018357347009964037108932824545469861417568 : Rat) / 33513433360917472242726539393217328223869769722108506759200375287265191536465)
def q11EdgeS004G017082F00LogH3 : Rat := ((216389574931286885840745885601502161814461581530455 : Rat) / 1512386714886363371514791829512323380626185224097197)
def q11EdgeS004G017082F00LogH4 : Rat := ((5425521273211213780773172 : Rat) / 48750463534426297342304859)
def q11EdgeS004G017082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F00LogP1 : Rat := ((8803102719402964961521 : Rat) / 4431860321311481576573169)
def q11EdgeS004G017082F00LogP2 : Rat := ((77494617488359876858016871711411621010633441 : Rat) / 19641385907615108720971322461199004943197210702561)
def q11EdgeS004G017082F00LogP3 : Rat := ((682193077950873398373595051754092891336462549656568218684400823761 : Rat) / 87047878859525901929159842579785268113947453823658459114806169577312185809)
def q11EdgeS004G017082F00LogP4 : Rat := ((6005415739667212469053731030405359085115109060235065467696252058543369997348792067500481 : Rat) / 385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721)
def q11EdgeS004G017082F00LogP5 : Rat := ((52866291629009806363930209016793656362296948200902437284133224790077623682371020371070437692404000360813991601 : Rat) / 1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849)
def q11EdgeS004G017082F00LogP6 : Rat := ((465387395604086428852019427550747350583669656771596290476632547525446393930710394725144315540395647289058836555388143360735382185121 : Rat) / 7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481)
theorem q11EdgeS004G017082F00LogH6_exact : hsum (q11EdgeS004G017082F00LogY ^ 2) 6 0 = q11EdgeS004G017082F00LogH6 := by
  have hBridge1 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt2 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge6 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge8 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082F00LogH5_exact : hsum (q11EdgeS004G017082F00LogY ^ 2) 5 1 = q11EdgeS004G017082F00LogH5 := by
  have hBridge1 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt2 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge6 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge8 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8803102719402964961521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4431860321311481576573169 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH6)) = q11EdgeS004G017082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 5 0 q11EdgeS004G017082F00LogH6 q11EdgeS004G017082F00LogH5 q11EdgeS004G017082F00LogH6_exact hBridge32
theorem q11EdgeS004G017082F00LogH4_exact : hsum (q11EdgeS004G017082F00LogY ^ 2) 4 2 = q11EdgeS004G017082F00LogH4 := by
  have hBridge1 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt2 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge6 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge8 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogH4 = N3.frac (5425521273211213780773172) (48750463534426297342304859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48750463534426297342304859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8803102719402964961521 : Int) * (1 : Int) * (48750463534426297342304859 : Int) = (8803102719402964961521 : Int) * 4431860321311481576573169 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH5) = N3.frac (8803102719402964961521) (48750463534426297342304859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48750463534426297342304859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48750463534426297342304859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48750463534426297342304859 + (8803102719402964961521 : Int) * 9) * (48750463534426297342304859 : Int) = (5425521273211213780773172 : Int) * 9 * 48750463534426297342304859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH5)) = N3.frac (5425521273211213780773172) (48750463534426297342304859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48750463534426297342304859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48750463534426297342304859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5425521273211213780773172 : Int) * 48750463534426297342304859 = (5425521273211213780773172 : Int) * 48750463534426297342304859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH5)) = q11EdgeS004G017082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 4 1 q11EdgeS004G017082F00LogH5 q11EdgeS004G017082F00LogH4 q11EdgeS004G017082F00LogH5_exact hBridge32
theorem q11EdgeS004G017082F00LogH3_exact : hsum (q11EdgeS004G017082F00LogY ^ 2) 3 3 = q11EdgeS004G017082F00LogH3 := by
  have hBridge1 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt2 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge6 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge8 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogH3 = N3.frac (216389574931286885840745885601502161814461581530455) (1512386714886363371514791829512323380626185224097197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F00LogH4 = N3.frac (5425521273211213780773172) (48750463534426297342304859) := rfl
  have hInt19 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48750463534426297342304859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216055244983766195930684547073189054375169317728171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8803102719402964961521 : Int) * (5425521273211213780773172 : Int) * (216055244983766195930684547073189054375169317728171 : Int) = (47761421074384272865905504044729634184609114612 : Int) * 4431860321311481576573169 * 48750463534426297342304859 := rfl
  have hBridge23 : ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH4) = N3.frac (47761421074384272865905504044729634184609114612) (216055244983766195930684547073189054375169317728171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216055244983766195930684547073189054375169317728171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1512386714886363371514791829512323380626185224097197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216055244983766195930684547073189054375169317728171 + (47761421074384272865905504044729634184609114612 : Int) * 7) * (1512386714886363371514791829512323380626185224097197 : Int) = (216389574931286885840745885601502161814461581530455 : Int) * 7 * 216055244983766195930684547073189054375169317728171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH4)) = N3.frac (216389574931286885840745885601502161814461581530455) (1512386714886363371514791829512323380626185224097197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1512386714886363371514791829512323380626185224097197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1512386714886363371514791829512323380626185224097197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216389574931286885840745885601502161814461581530455 : Int) * 1512386714886363371514791829512323380626185224097197 = (216389574931286885840745885601502161814461581530455 : Int) * 1512386714886363371514791829512323380626185224097197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH4)) = q11EdgeS004G017082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 3 2 q11EdgeS004G017082F00LogH4 q11EdgeS004G017082F00LogH3 q11EdgeS004G017082F00LogH4_exact hBridge32
theorem q11EdgeS004G017082F00LogH2_exact : hsum (q11EdgeS004G017082F00LogY ^ 2) 2 4 = q11EdgeS004G017082F00LogH2 := by
  have hBridge1 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt2 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge6 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge8 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogH2 = N3.frac (6712211170461134764743555100006958018357347009964037108932824545469861417568) (33513433360917472242726539393217328223869769722108506759200375287265191536465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F00LogH3 = N3.frac (216389574931286885840745885601502161814461581530455) (1512386714886363371514791829512323380626185224097197) := rfl
  have hInt19 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1512386714886363371514791829512323380626185224097197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6702686672183494448545307878643465644773953944421701351840075057453038307293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8803102719402964961521 : Int) * (216389574931286885840745885601502161814461581530455 : Int) * (6702686672183494448545307878643465644773953944421701351840075057453038307293 : Int) = (1904899655528063239649444272698474716678613108467151418549897603364622055 : Int) * 4431860321311481576573169 * 1512386714886363371514791829512323380626185224097197 := rfl
  have hBridge23 : ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH3) = N3.frac (1904899655528063239649444272698474716678613108467151418549897603364622055) (6702686672183494448545307878643465644773953944421701351840075057453038307293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6702686672183494448545307878643465644773953944421701351840075057453038307293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33513433360917472242726539393217328223869769722108506759200375287265191536465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6702686672183494448545307878643465644773953944421701351840075057453038307293 + (1904899655528063239649444272698474716678613108467151418549897603364622055 : Int) * 5) * (33513433360917472242726539393217328223869769722108506759200375287265191536465 : Int) = (6712211170461134764743555100006958018357347009964037108932824545469861417568 : Int) * 5 * 6702686672183494448545307878643465644773953944421701351840075057453038307293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH3)) = N3.frac (6712211170461134764743555100006958018357347009964037108932824545469861417568) (33513433360917472242726539393217328223869769722108506759200375287265191536465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33513433360917472242726539393217328223869769722108506759200375287265191536465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33513433360917472242726539393217328223869769722108506759200375287265191536465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6712211170461134764743555100006958018357347009964037108932824545469861417568 : Int) * 33513433360917472242726539393217328223869769722108506759200375287265191536465 = (6712211170461134764743555100006958018357347009964037108932824545469861417568 : Int) * 33513433360917472242726539393217328223869769722108506759200375287265191536465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH3)) = q11EdgeS004G017082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 2 3 q11EdgeS004G017082F00LogH3 q11EdgeS004G017082F00LogH2 q11EdgeS004G017082F00LogH3_exact hBridge32
theorem q11EdgeS004G017082F00LogH1_exact : hsum (q11EdgeS004G017082F00LogY ^ 2) 1 5 = q11EdgeS004G017082F00LogH1 := by
  have hBridge1 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt2 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge6 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge8 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogH1 = N3.frac (49568040132130104856446379424976804171158154949178776250984393480946162301191616028192214903834770123) (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F00LogH2 = N3.frac (6712211170461134764743555100006958018357347009964037108932824545469861417568) (33513433360917472242726539393217328223869769722108506759200375287265191536465) := rfl
  have hInt19 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33513433360917472242726539393217328223869769722108506759200375287265191536465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8803102719402964961521 : Int) * (6712211170461134764743555100006958018357347009964037108932824545469861417568 : Int) * (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 : Int) = (59088284407893373847365112780898451118627460521740565915361249561770607905885162188387491633400928 : Int) * 4431860321311481576573169 * 33513433360917472242726539393217328223869769722108506759200375287265191536465 := rfl
  have hBridge23 : ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH2) = N3.frac (59088284407893373847365112780898451118627460521740565915361249561770607905885162188387491633400928) (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 + (59088284407893373847365112780898451118627460521740565915361249561770607905885162188387491633400928 : Int) * 3) * (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 : Int) = (49568040132130104856446379424976804171158154949178776250984393480946162301191616028192214903834770123 : Int) * 3 * 148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH2)) = N3.frac (49568040132130104856446379424976804171158154949178776250984393480946162301191616028192214903834770123) (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49568040132130104856446379424976804171158154949178776250984393480946162301191616028192214903834770123 : Int) * 148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 = (49568040132130104856446379424976804171158154949178776250984393480946162301191616028192214903834770123 : Int) * 148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH2)) = q11EdgeS004G017082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 1 4 q11EdgeS004G017082F00LogH2 q11EdgeS004G017082F00LogH1 q11EdgeS004G017082F00LogH2_exact hBridge32
theorem q11EdgeS004G017082F00LogH0_exact : hsum (q11EdgeS004G017082F00LogY ^ 2) 0 6 = q11EdgeS004G017082F00LogH0 := by
  have hBridge1 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt2 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge6 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge8 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F00LogH0 = N3.frac (658686630279805118857052382463886374751562581231111995050989377387847759107793971791487072207552724840066167171016450275823948) (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F00LogH1 = N3.frac (49568040132130104856446379424976804171158154949178776250984393480946162301191616028192214903834770123) (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585) := rfl
  have hInt19 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8803102719402964961521 : Int) * (49568040132130104856446379424976804171158154949178776250984393480946162301191616028192214903834770123 : Int) * (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 : Int) = (436352548882629828708053418852962571824838439211287290239234521961210830803656205536155168039828471126436805294956575437083 : Int) * 4431860321311481576573169 * 148526855543166634447797042936587717160118582465971107055207096694153175079857192598011482236604107585 := rfl
  have hBridge23 : ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH1) = N3.frac (436352548882629828708053418852962571824838439211287290239234521961210830803656205536155168039828471126436805294956575437083) (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 + (436352548882629828708053418852962571824838439211287290239234521961210830803656205536155168039828471126436805294956575437083 : Int) * 1) * (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 : Int) = (658686630279805118857052382463886374751562581231111995050989377387847759107793971791487072207552724840066167171016450275823948 : Int) * 1 * 658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH1)) = N3.frac (658686630279805118857052382463886374751562581231111995050989377387847759107793971791487072207552724840066167171016450275823948) (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (658686630279805118857052382463886374751562581231111995050989377387847759107793971791487072207552724840066167171016450275823948 : Int) * 658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 = (658686630279805118857052382463886374751562581231111995050989377387847759107793971791487072207552724840066167171016450275823948 : Int) * 658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F00LogY ^ 2) * q11EdgeS004G017082F00LogH1)) = q11EdgeS004G017082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 0 5 q11EdgeS004G017082F00LogH1 q11EdgeS004G017082F00LogH0 q11EdgeS004G017082F00LogH1_exact hBridge32
theorem q11EdgeS004G017082F00LogP0_exact : (q11EdgeS004G017082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F00LogP0 := by
  have hBridge1 : q11EdgeS004G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082F00LogP1_exact : (q11EdgeS004G017082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F00LogP1 := by
  have hBridge1 : q11EdgeS004G017082F00LogP1 = N3.frac (8803102719402964961521) (4431860321311481576573169) := rfl
  have hBridge2 : q11EdgeS004G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt4 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge8 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge10 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8803102719402964961521 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 1 * 4431860321311481576573169 := rfl
  have hBridge15 : (q11EdgeS004G017082F00LogP0 * (q11EdgeS004G017082F00LogY ^ 2)) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8803102719402964961521 : Int) * 4431860321311481576573169 = (8803102719402964961521 : Int) * 4431860321311481576573169 := rfl
  have hBridge19 : (q11EdgeS004G017082F00LogP0 * (q11EdgeS004G017082F00LogY ^ 2)) = q11EdgeS004G017082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 0 q11EdgeS004G017082F00LogP0 q11EdgeS004G017082F00LogP1 q11EdgeS004G017082F00LogP0_exact hBridge19
theorem q11EdgeS004G017082F00LogP2_exact : (q11EdgeS004G017082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F00LogP2 := by
  have hBridge1 : q11EdgeS004G017082F00LogP2 = N3.frac (77494617488359876858016871711411621010633441) (19641385907615108720971322461199004943197210702561) := rfl
  have hBridge2 : q11EdgeS004G017082F00LogP1 = N3.frac (8803102719402964961521) (4431860321311481576573169) := rfl
  have hBridge3 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt4 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge8 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge10 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge9.trans hBridge8
  have hInt11 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19641385907615108720971322461199004943197210702561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8803102719402964961521 : Int) * (8803102719402964961521 : Int) * (19641385907615108720971322461199004943197210702561 : Int) = (77494617488359876858016871711411621010633441 : Int) * 4431860321311481576573169 * 4431860321311481576573169 := rfl
  have hBridge15 : (q11EdgeS004G017082F00LogP1 * (q11EdgeS004G017082F00LogY ^ 2)) = N3.frac (77494617488359876858016871711411621010633441) (19641385907615108720971322461199004943197210702561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19641385907615108720971322461199004943197210702561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19641385907615108720971322461199004943197210702561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77494617488359876858016871711411621010633441 : Int) * 19641385907615108720971322461199004943197210702561 = (77494617488359876858016871711411621010633441 : Int) * 19641385907615108720971322461199004943197210702561 := rfl
  have hBridge19 : (q11EdgeS004G017082F00LogP1 * (q11EdgeS004G017082F00LogY ^ 2)) = q11EdgeS004G017082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 1 q11EdgeS004G017082F00LogP1 q11EdgeS004G017082F00LogP2 q11EdgeS004G017082F00LogP1_exact hBridge19
theorem q11EdgeS004G017082F00LogP3_exact : (q11EdgeS004G017082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F00LogP3 := by
  have hBridge1 : q11EdgeS004G017082F00LogP3 = N3.frac (682193077950873398373595051754092891336462549656568218684400823761) (87047878859525901929159842579785268113947453823658459114806169577312185809) := rfl
  have hBridge2 : q11EdgeS004G017082F00LogP2 = N3.frac (77494617488359876858016871711411621010633441) (19641385907615108720971322461199004943197210702561) := rfl
  have hBridge3 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt4 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge8 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge10 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge9.trans hBridge8
  have hInt11 : (19641385907615108720971322461199004943197210702561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87047878859525901929159842579785268113947453823658459114806169577312185809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77494617488359876858016871711411621010633441 : Int) * (8803102719402964961521 : Int) * (87047878859525901929159842579785268113947453823658459114806169577312185809 : Int) = (682193077950873398373595051754092891336462549656568218684400823761 : Int) * 19641385907615108720971322461199004943197210702561 * 4431860321311481576573169 := rfl
  have hBridge15 : (q11EdgeS004G017082F00LogP2 * (q11EdgeS004G017082F00LogY ^ 2)) = N3.frac (682193077950873398373595051754092891336462549656568218684400823761) (87047878859525901929159842579785268113947453823658459114806169577312185809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87047878859525901929159842579785268113947453823658459114806169577312185809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87047878859525901929159842579785268113947453823658459114806169577312185809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (682193077950873398373595051754092891336462549656568218684400823761 : Int) * 87047878859525901929159842579785268113947453823658459114806169577312185809 = (682193077950873398373595051754092891336462549656568218684400823761 : Int) * 87047878859525901929159842579785268113947453823658459114806169577312185809 := rfl
  have hBridge19 : (q11EdgeS004G017082F00LogP2 * (q11EdgeS004G017082F00LogY ^ 2)) = q11EdgeS004G017082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 2 q11EdgeS004G017082F00LogP2 q11EdgeS004G017082F00LogP3 q11EdgeS004G017082F00LogP2_exact hBridge19
theorem q11EdgeS004G017082F00LogP4_exact : (q11EdgeS004G017082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F00LogP4 := by
  have hBridge1 : q11EdgeS004G017082F00LogP4 = N3.frac (6005415739667212469053731030405359085115109060235065467696252058543369997348792067500481) (385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721) := rfl
  have hBridge2 : q11EdgeS004G017082F00LogP3 = N3.frac (682193077950873398373595051754092891336462549656568218684400823761) (87047878859525901929159842579785268113947453823658459114806169577312185809) := rfl
  have hBridge3 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt4 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge8 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge10 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge9.trans hBridge8
  have hInt11 : (87047878859525901929159842579785268113947453823658459114806169577312185809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (682193077950873398373595051754092891336462549656568218684400823761 : Int) * (8803102719402964961521 : Int) * (385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721 : Int) = (6005415739667212469053731030405359085115109060235065467696252058543369997348792067500481 : Int) * 87047878859525901929159842579785268113947453823658459114806169577312185809 * 4431860321311481576573169 := rfl
  have hBridge15 : (q11EdgeS004G017082F00LogP3 * (q11EdgeS004G017082F00LogY ^ 2)) = N3.frac (6005415739667212469053731030405359085115109060235065467696252058543369997348792067500481) (385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6005415739667212469053731030405359085115109060235065467696252058543369997348792067500481 : Int) * 385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721 = (6005415739667212469053731030405359085115109060235065467696252058543369997348792067500481 : Int) * 385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721 := rfl
  have hBridge19 : (q11EdgeS004G017082F00LogP3 * (q11EdgeS004G017082F00LogY ^ 2)) = q11EdgeS004G017082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 3 q11EdgeS004G017082F00LogP3 q11EdgeS004G017082F00LogP4 q11EdgeS004G017082F00LogP3_exact hBridge19
theorem q11EdgeS004G017082F00LogP5_exact : (q11EdgeS004G017082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F00LogP5 := by
  have hBridge1 : q11EdgeS004G017082F00LogP5 = N3.frac (52866291629009806363930209016793656362296948200902437284133224790077623682371020371070437692404000360813991601) (1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849) := rfl
  have hBridge2 : q11EdgeS004G017082F00LogP4 = N3.frac (6005415739667212469053731030405359085115109060235065467696252058543369997348792067500481) (385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721) := rfl
  have hBridge3 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt4 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge8 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge10 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge9.trans hBridge8
  have hInt11 : (385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6005415739667212469053731030405359085115109060235065467696252058543369997348792067500481 : Int) * (8803102719402964961521 : Int) * (1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849 : Int) = (52866291629009806363930209016793656362296948200902437284133224790077623682371020371070437692404000360813991601 : Int) * 385784040371861388176096215419708356260048266145379498844693757647151104103525175579250603211958721 * 4431860321311481576573169 := rfl
  have hBridge15 : (q11EdgeS004G017082F00LogP4 * (q11EdgeS004G017082F00LogY ^ 2)) = N3.frac (52866291629009806363930209016793656362296948200902437284133224790077623682371020371070437692404000360813991601) (1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52866291629009806363930209016793656362296948200902437284133224790077623682371020371070437692404000360813991601 : Int) * 1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849 = (52866291629009806363930209016793656362296948200902437284133224790077623682371020371070437692404000360813991601 : Int) * 1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849 := rfl
  have hBridge19 : (q11EdgeS004G017082F00LogP4 * (q11EdgeS004G017082F00LogY ^ 2)) = q11EdgeS004G017082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 4 q11EdgeS004G017082F00LogP4 q11EdgeS004G017082F00LogP5 q11EdgeS004G017082F00LogP4_exact hBridge19
theorem q11EdgeS004G017082F00LogP6_exact : (q11EdgeS004G017082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F00LogP6 := by
  have hBridge1 : q11EdgeS004G017082F00LogP6 = N3.frac (465387395604086428852019427550747350583669656771596290476632547525446393930710394725144315540395647289058836555388143360735382185121) (7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481) := rfl
  have hBridge2 : q11EdgeS004G017082F00LogP5 = N3.frac (52866291629009806363930209016793656362296948200902437284133224790077623682371020371070437692404000360813991601) (1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849) := rfl
  have hBridge3 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hInt4 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge8 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge10 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge9.trans hBridge8
  have hInt11 : (1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52866291629009806363930209016793656362296948200902437284133224790077623682371020371070437692404000360813991601 : Int) * (8803102719402964961521 : Int) * (7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481 : Int) = (465387395604086428852019427550747350583669656771596290476632547525446393930710394725144315540395647289058836555388143360735382185121 : Int) * 1709740981119279192281413841675411460207111020238703137040909461989315709810364456067404979323410120438804494456419464156849 * 4431860321311481576573169 := rfl
  have hBridge15 : (q11EdgeS004G017082F00LogP5 * (q11EdgeS004G017082F00LogY ^ 2)) = N3.frac (465387395604086428852019427550747350583669656771596290476632547525446393930710394725144315540395647289058836555388143360735382185121) (7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (465387395604086428852019427550747350583669656771596290476632547525446393930710394725144315540395647289058836555388143360735382185121 : Int) * 7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481 = (465387395604086428852019427550747350583669656771596290476632547525446393930710394725144315540395647289058836555388143360735382185121 : Int) * 7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481 := rfl
  have hBridge19 : (q11EdgeS004G017082F00LogP5 * (q11EdgeS004G017082F00LogY ^ 2)) = q11EdgeS004G017082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00LogY ^ 2) 5 q11EdgeS004G017082F00LogP5 q11EdgeS004G017082F00LogP6 q11EdgeS004G017082F00LogP5_exact hBridge19
def q11EdgeS004G017082F00LogPositive : QI := ⟨((2188298732413 : Rat) / 1099511627776), ((2188298732415 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082F00LogPositive_exact : logPos q11EdgeS004G017082F00LogArgument q11EdgeS004G017082F00LogK = q11EdgeS004G017082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082F00LogArgument q11EdgeS004G017082F00LogK q11EdgeS004G017082F00LogDown q11EdgeS004G017082F00LogUp q11EdgeS004G017082F00LogY q11EdgeS004G017082F00LogH0 q11EdgeS004G017082F00LogP6 q11EdgeS004G017082F00LogPositive
    q11EdgeS004G017082F00LogDown_exact q11EdgeS004G017082F00LogUp_exact q11EdgeS004G017082F00LogY_exact q11EdgeS004G017082F00LogH0_exact q11EdgeS004G017082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F00LogDown = N3.frac (1005686776487) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082F00LogUp = N3.frac (125710847061) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G017082F00LogY = N3.frac (-93824851289) (2105198404263) := rfl
  have hBridge7 : q11EdgeS004G017082F00LogH0 = N3.frac (658686630279805118857052382463886374751562581231111995050989377387847759107793971791487072207552724840066167171016450275823948) (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865) := rfl
  have hBridge8 : q11EdgeS004G017082F00LogP6 = N3.frac (465387395604086428852019427550747350583669656771596290476632547525446393930710394725144315540395647289058836555388143360735382185121) (7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1005686776487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005686776486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2105198404263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105198404262 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-93824851289 : Int) * 1 < (0 : Int) * 2105198404263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93824851288 rfl
  have hBridge16 : q11EdgeS004G017082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082F00LogY) = N3.frac (93824851289) (2105198404263) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-93824851289) (2105198404263))
  have hInt18 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-93824851289 : Int) * (658686630279805118857052382463886374751562581231111995050989377387847759107793971791487072207552724840066167171016450275823948 : Int) * (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 : Int) = (-61801175132055239736663909433557290524058683504386065475763182305733515274060664724186935466039639350745944443740832278101844953044868972 : Int) * 2105198404263 * 658250277730922489028344329045033412179737742791900707760750142865886548276990315585950917039512896368939730365721493700386865 := rfl
  have hBridge22 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0) = N3.frac (-61801175132055239736663909433557290524058683504386065475763182305733515274060664724186935466039639350745944443740832278101844953044868972) (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61801175132055239736663909433557290524058683504386065475763182305733515274060664724186935466039639350745944443740832278101844953044868972 : Int) * (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 : Int) = (-123602350264110479473327818867114581048117367008772130951526364611467030548121329448373870932079278701491888887481664556203689906089737944 : Int) * 1 * 1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) = N3.frac (-123602350264110479473327818867114581048117367008772130951526364611467030548121329448373870932079278701491888887481664556203689906089737944) (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15951789790561193721314185866299449794978655107313741143732666828309624515979903869202474662021918725063232413255919784948434200526549086131383596868874647242503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93824851289 : Int) * (465387395604086428852019427550747350583669656771596290476632547525446393930710394725144315540395647289058836555388143360735382185121 : Int) * (15951789790561193721314185866299449794978655107313741143732666828309624515979903869202474662021918725063232413255919784948434200526549086131383596868874647242503 : Int) = (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969 : Int) * 2105198404263 * 7577333213942696436723717325904410166114583104930762519776200764024749714298849855266124907287801589292170390260318177739778734784271325565340984481 := rfl
  have hBridge32 : ((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) = N3.frac (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969) (15951789790561193721314185866299449794978655107313741143732666828309624515979903869202474662021918725063232413255919784948434200526549086131383596868874647242503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2105198404263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-93824851289 : Int) * (-93824851289 : Int) * (4431860321311481576573169 : Int) = (8803102719402964961521 : Int) * 2105198404263 * 2105198404263 := rfl
  have hBridge37 : (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) = N3.frac (8803102719402964961521) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082F00LogY ^ 2) = (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogY) := pow_two q11EdgeS004G017082F00LogY
  have hBridge39 : (q11EdgeS004G017082F00LogY ^ 2) = N3.frac (8803102719402964961521) (4431860321311481576573169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4431860321311481576573169 - (8803102719402964961521 : Int) * 1) * (4431860321311481576573169 : Int) = (4423057218592078611611648 : Int) * 1 * 4431860321311481576573169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2)) = N3.frac (4423057218592078611611648) (4431860321311481576573169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15951789790561193721314185866299449794978655107313741143732666828309624515979903869202474662021918725063232413255919784948434200526549086131383596868874647242503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4431860321311481576573169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15920104395737405843950468194762053868273107143611161352308047231981661499197476549351912164970613339975064201425171379895151077482109202449786574347414825598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4423057218592078611611648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969 : Int) * 4431860321311481576573169 * (15920104395737405843950468194762053868273107143611161352308047231981661499197476549351912164970613339975064201425171379895151077482109202449786574347414825598976 : Int) = (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969 : Int) * 15951789790561193721314185866299449794978655107313741143732666828309624515979903869202474662021918725063232413255919784948434200526549086131383596868874647242503 * (4423057218592078611611648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))) = N3.frac (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969) (15920104395737405843950468194762053868273107143611161352308047231981661499197476549351912164970613339975064201425171379895151077482109202449786574347414825598976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15920104395737405843950468194762053868273107143611161352308047231981661499197476549351912164970613339975064201425171379895151077482109202449786574347414825598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969 : Int) * (7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488 : Int) = (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969 : Int) * 1 * 15920104395737405843950468194762053868273107143611161352308047231981661499197476549351912164970613339975064201425171379895151077482109202449786574347414825598976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2)))) = N3.frac (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969) (7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G017082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G017082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((125710847061 : Int) * 1099511627776 - (1005686776487 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G017082F00LogUp - q11EdgeS004G017082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1005686776487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1005686776487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1005686776487 : Int) = (1 : Int) * 1099511627776 * (1005686776487 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082F00LogUp - q11EdgeS004G017082F00LogDown) / q11EdgeS004G017082F00LogDown) = N3.frac (1) (1005686776487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3064620096179450624960465127491695369642573125145148560319299092156469838595514235750243091756843067945199858774345490629816582415306021471583915561877353927802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-123602350264110479473327818867114581048117367008772130951526364611467030548121329448373870932079278701491888887481664556203689906089737944 : Int) * 7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488 - (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969 : Int) * 1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495) * (3064620096179450624960465127491695369642573125145148560319299092156469838595514235750243091756843067945199858774345490629816582415306021471583915561877353927802880 : Int) = (-273350133785310202071115022912363442296025851225072071296987773179987265187012192181553068692081534773797403634683309519477958288559759002543260751288457895308921 : Int) * 1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 * 7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) = N3.frac (-273350133785310202071115022912363442296025851225072071296987773179987265187012192181553068692081534773797403634683309519477958288559759002543260751288457895308921) (3064620096179450624960465127491695369642573125145148560319299092156469838595514235750243091756843067945199858774345490629816582415306021471583915561877353927802880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3064620096179450624960465127491695369642573125145148560319299092156469838595514235750243091756843067945199858774345490629816582415306021471583915561877353927802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (292264947526879370208784592389268433536774933352007728607110890594145759448577331137680348563846880716819749715265797675115259400873758456381217533290610688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-273350133785310202071115022912363442296025851225072071296987773179987265187012192181553068692081534773797403634683309519477958288559759002543260751288457895308921 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3064620096179450624960465127491695369642573125145148560319299092156469838595514235750243091756843067945199858774345490629816582415306021471583915561877353927802880) * (292264947526879370208784592389268433536774933352007728607110890594145759448577331137680348563846880716819749715265797675115259400873758456381217533290610688000000000000000000000 : Int) = (581679172866544119439402900711722271154510765862142445208406929365895304905696913905261543630726239529871966145122876927543656364800937194546537116325345617730521933284913231063 : Int) * 3064620096179450624960465127491695369642573125145148560319299092156469838595514235750243091756843067945199858774345490629816582415306021471583915561877353927802880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) + ((q11EdgeS004G017082F00LogK : Rat) * L2.lo)) = N3.frac (581679172866544119439402900711722271154510765862142445208406929365895304905696913905261543630726239529871966145122876927543656364800937194546537116325345617730521933284913231063) (292264947526879370208784592389268433536774933352007728607110890594145759448577331137680348563846880716819749715265797675115259400873758456381217533290610688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-123602350264110479473327818867114581048117367008772130951526364611467030548121329448373870932079278701491888887481664556203689906089737944 : Int) * 7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488 + (43664903184328421507743801777287779669323552898496693793114095701072232853890214955213155434641313279118841336580649562494809915199557693470969 : Int) * 1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495) * (1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960 : Int) = (-91116711261770056149713190326492960444432827571160575305950680445844348163052834118644590398872006419889239653624028199323376373819865293846542015876344640887597 : Int) * 1385747434284814588393410606882509741986301844667342900458671500745113635051517124491848648373024045554701207283138373932735235223765205495 * 7960052197868702921975234097381026934136553571805580676154023615990830749598738274675956082485306669987532100712585689947575538741054601224893287173707412799488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) = N3.frac (-91116711261770056149713190326492960444432827571160575305950680445844348163052834118644590398872006419889239653624028199323376373819865293846542015876344640887597) (1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1005686776487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-91116711261770056149713190326492960444432827571160575305950680445844348163052834118644590398872006419889239653624028199323376373819865293846542015876344640887597 : Int) * 1005686776487 + (1 : Int) * 1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960) * (1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960 : Int) = (-91116711260754292538275248940837766889069006027696884297467572647369634137187020325475533063426425523745206905373735998477245800459444303704600460747385581001517 : Int) * 1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960 * 1005686776487 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) + ((q11EdgeS004G017082F00LogUp - q11EdgeS004G017082F00LogDown) / q11EdgeS004G017082F00LogDown)) = N3.frac (-91116711260754292538275248940837766889069006027696884297467572647369634137187020325475533063426425523745206905373735998477245800459444303704600460747385581001517) (1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (97421649175626456736261530796422811178924977784002576202370296864715253149525777045893449521282293572273249905088599225038419800291252818793739177763536896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-91116711260754292538275248940837766889069006027696884297467572647369634137187020325475533063426425523745206905373735998477245800459444303704600460747385581001517 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960) * (97421649175626456736261530796422811178924977784002576202370296864715253149525777045893449521282293572273249905088599225038419800291252818793739177763536896000000000000000000000 : Int) = (193893057622278244982350555945883986647441324767146913871193498556806060817221625659714735754614282427551357902517836529402478238019292760226160880698263654114186586184414031459 : Int) * 1021540032059816874986821709163898456547524375048382853439766364052156612865171411916747697252281022648399952924781830209938860805102007157194638520625784642600960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) + ((q11EdgeS004G017082F00LogUp - q11EdgeS004G017082F00LogDown) / q11EdgeS004G017082F00LogDown)) + ((q11EdgeS004G017082F00LogK : Rat) * L2.hi)) = N3.frac (193893057622278244982350555945883986647441324767146913871193498556806060817221625659714735754614282427551357902517836529402478238019292760226160880698263654114186586184414031459) (97421649175626456736261530796422811178924977784002576202370296864715253149525777045893449521282293572273249905088599225038419800291252818793739177763536896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (292264947526879370208784592389268433536774933352007728607110890594145759448577331137680348563846880716819749715265797675115259400873758456381217533290610688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2188298732413 : Int) * 292264947526879370208784592389268433536774933352007728607110890594145759448577331137680348563846880716819749715265797675115259400873758456381217533290610688000000000000000000000 ≤ (581679172866544119439402900711722271154510765862142445208406929365895304905696913905261543630726239529871966145122876927543656364800937194546537116325345617730521933284913231063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69131703095369272240863108609057903729582306356314481596712356577660398881386944988118602884131362573555526311594678359333870252047935753427826451604587640165421468998736805888 rfl
  have hInt115 : (581679172866544119439402900711722271154510765862142445208406929365895304905696913905261543630726239529871966145122876927543656364800937194546537116325345617730521933284913231063 : Int) * 1099511627776 < ((2188298732413 : Int)+1) * 292264947526879370208784592389268433536774933352007728607110890594145759448577331137680348563846880716819749715265797675115259400873758456381217533290610688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223133244431510097967921483780210529807192626995693247010398534016485360567190386149561745679715518143264223403671119315781389148825822702953391081686023047834578531001263194111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) + ((q11EdgeS004G017082F00LogK : Rat) * L2.lo))) = N3.frac (2188298732413) 1099511627776 := root129_rdn_cert (2188298732413 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (97421649175626456736261530796422811178924977784002576202370296864715253149525777045893449521282293572273249905088599225038419800291252818793739177763536896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2188298732415 : Int)-1) * 97421649175626456736261530796422811178924977784002576202370296864715253149525777045893449521282293572273249905088599225038419800291252818793739177763536896000000000000000000000 < (193893057622278244982350555945883986647441324767146913871193498556806060817221625659714735754614282427551357902517836529402478238019292760226160880698263654114186586184414031459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32133961813444807714195937544462184239619246893474622760871822527423328114865885841719234867013653490920078802756552706061381510214340616523204885786985805809584650219562205183 rfl
  have hInt119 : (193893057622278244982350555945883986647441324767146913871193498556806060817221625659714735754614282427551357902517836529402478238019292760226160880698263654114186586184414031459 : Int) * 1099511627776 ≤ (2188298732415 : Int) * 97421649175626456736261530796422811178924977784002576202370296864715253149525777045893449521282293572273249905088599225038419800291252818793739177763536896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65287687362181649022065593251960626939305730890527953441498474337291925034659891204174214654268640081353171102332046518977038290076912202270534291976551090190415349780437794816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) + ((q11EdgeS004G017082F00LogUp - q11EdgeS004G017082F00LogDown) / q11EdgeS004G017082F00LogDown)) + ((q11EdgeS004G017082F00LogK : Rat) * L2.hi))) = N3.frac (2188298732415) 1099511627776 := root129_rup_cert (2188298732415 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082F00LogPositive.lo = N3.frac (2188298732413) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G017082F00LogPositive.hi = N3.frac (2188298732415) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2188298732413 : Int) * 1099511627776 = (2188298732413 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) + ((q11EdgeS004G017082F00LogK : Rat) * L2.lo))) = q11EdgeS004G017082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2188298732415 : Int) * 1099511627776 = (2188298732415 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082F00LogY * q11EdgeS004G017082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F00LogY) * q11EdgeS004G017082F00LogP6) / ((1 : Rat) - (q11EdgeS004G017082F00LogY ^ 2))))) + ((q11EdgeS004G017082F00LogUp - q11EdgeS004G017082F00LogDown) / q11EdgeS004G017082F00LogDown)) + ((q11EdgeS004G017082F00LogK : Rat) * L2.hi))) = q11EdgeS004G017082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082F00LogValue : QI := ⟨((2188298732413 : Rat) / 1099511627776), ((2188298732415 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082F00LogValue_exact : logI q11EdgeS004G017082F00LogArgument = q11EdgeS004G017082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082F00LogArgument q11EdgeS004G017082F00LogK q11EdgeS004G017082F00LogPositive q11EdgeS004G017082F00LogValue q11EdgeS004G017082F00LogK_exact q11EdgeS004G017082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F00LogArgument = N3.frac (921498017131730374745019205680389499353721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (921498017131730374745019205680389499353721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921498017131730374745019205680389499353720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F00LogPositive.lo = N3.frac (2188298732413) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G017082F00LogPositive.hi = N3.frac (2188298732415) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082F00LogValue.lo = N3.frac (2188298732413) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G017082F00LogValue.hi = N3.frac (2188298732415) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2188298732413 : Int) * 1099511627776 = (2188298732413 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G017082F00LogPositive.lo = q11EdgeS004G017082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2188298732415 : Int) * 1099511627776 = (2188298732415 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082F00LogPositive.hi = q11EdgeS004G017082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082F00AtanMagnitude : Rat := ((307690481667578891687 : Rat) / 87836416487500000000)
def q11EdgeS004G017082F00AtanReduced : Rat := ((87836416487500000000 : Rat) / 307690481667578891687)
def q11EdgeS004G017082F00AtanRatio : Rat := ((43655184282421108313 : Rat) / 1318598343157815566748)
def q11EdgeS004G017082F00AtanDown : Rat := ((9100455605 : Rat) / 274877906944)
def q11EdgeS004G017082F00AtanUp : Rat := ((36401822421 : Rat) / 1099511627776)
def q11EdgeS004G017082F00AtanIndex : Nat := 1
theorem q11EdgeS004G017082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082F00AtanArgument = q11EdgeS004G017082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082F00AtanArgument = N3.frac (307690481667578891687) (87836416487500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt5 : (0 : Int) * 87836416487500000000 ≤ (307690481667578891687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307690481667578891687 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082F00AtanMagnitude = N3.frac (307690481667578891687) (87836416487500000000) := rfl
  have hInt8 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (307690481667578891687 : Int) * 87836416487500000000 = (307690481667578891687 : Int) * 87836416487500000000 := rfl
  have hBridge11 : q11EdgeS004G017082F00AtanArgument = q11EdgeS004G017082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082F00AtanMagnitude = q11EdgeS004G017082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G017082F00AtanMagnitude = N3.frac (307690481667578891687) (87836416487500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt5 : (1 : Int) * 87836416487500000000 < (307690481667578891687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219854065180078891686 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87836416487500000000 * (307690481667578891687 : Int) = (87836416487500000000 : Int) * 1 * (307690481667578891687 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082F00AtanMagnitude) = N3.frac (87836416487500000000) (307690481667578891687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082F00AtanReduced = N3.frac (87836416487500000000) (307690481667578891687) := rfl
  have hInt14 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87836416487500000000 : Int) * 307690481667578891687 = (87836416487500000000 : Int) * 307690481667578891687 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082F00AtanMagnitude) = q11EdgeS004G017082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082F00AtanIndex_exact : atIdx q11EdgeS004G017082F00AtanReduced = q11EdgeS004G017082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G017082F00AtanReduced = N3.frac (87836416487500000000) (307690481667578891687) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (307690481667578891687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307690481667578891686 rfl
  have hInt12 : (1 : Int) * 307690481667578891687 ≤ (87836416487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395000850232421108313 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (307690481667578891687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307690481667578891686 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (87836416487500000000 : Int) * 8 < (3 : Int) * 307690481667578891687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220380113102736675060 rfl
  have hBridge25 : q11EdgeS004G017082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G017082F00AtanIndex]
theorem q11EdgeS004G017082F00AtanRatio_exact : (q11EdgeS004G017082F00AtanReduced - (q11EdgeS004G017082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082F00AtanReduced * ((q11EdgeS004G017082F00AtanIndex : Rat) / 4)) = q11EdgeS004G017082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G017082F00AtanReduced = N3.frac (87836416487500000000) (307690481667578891687) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G017082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G017082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1230761926670315566748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87836416487500000000 : Int) * 4 - (1 : Int) * 307690481667578891687) * (1230761926670315566748 : Int) = (43655184282421108313 : Int) * 307690481667578891687 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082F00AtanReduced - ((q11EdgeS004G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (43655184282421108313) (1230761926670315566748) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87836416487500000000 : Int) * (1 : Int) * (307690481667578891687 : Int) = (21959104121875000000 : Int) * 307690481667578891687 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082F00AtanReduced * ((q11EdgeS004G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21959104121875000000) (307690481667578891687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 307690481667578891687 + (21959104121875000000 : Int) * 1) * (307690481667578891687 : Int) = (329649585789453891687 : Int) * 1 * 307690481667578891687 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082F00AtanReduced * ((q11EdgeS004G017082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (329649585789453891687) (307690481667578891687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1230761926670315566748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (307690481667578891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1318598343157815566748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329649585789453891687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (43655184282421108313 : Int) * 307690481667578891687 * (1318598343157815566748 : Int) = (43655184282421108313 : Int) * 1230761926670315566748 * (329649585789453891687 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082F00AtanReduced - ((q11EdgeS004G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F00AtanReduced * ((q11EdgeS004G017082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (43655184282421108313) (1318598343157815566748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082F00AtanRatio = N3.frac (43655184282421108313) (1318598343157815566748) := rfl
  have hInt35 : (1318598343157815566748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1318598343157815566748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (43655184282421108313 : Int) * 1318598343157815566748 = (43655184282421108313 : Int) * 1318598343157815566748 := rfl
  have hBridge38 : ((q11EdgeS004G017082F00AtanReduced - ((q11EdgeS004G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F00AtanReduced * ((q11EdgeS004G017082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082F00AtanDown_exact : rdn q11EdgeS004G017082F00AtanRatio = q11EdgeS004G017082F00AtanDown := by
  have hBridge1 : q11EdgeS004G017082F00AtanRatio = N3.frac (43655184282421108313) (1318598343157815566748) := rfl
  have hInt2 : 0 < (1318598343157815566748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36401822420 : Int) * 1318598343157815566748 ≤ (43655184282421108313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289059007656282411728 rfl
  have hInt4 : (43655184282421108313 : Int) * 1099511627776 < ((36401822420 : Int)+1) * 1318598343157815566748 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029539335501533155019 rfl
  have hBridge5 : (rdn q11EdgeS004G017082F00AtanRatio) = N3.frac (36401822420) 1099511627776 := root129_rdn_cert (36401822420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36401822420 : Int) * 274877906944 = (9100455605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082F00AtanRatio) = q11EdgeS004G017082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082F00AtanUp_exact : rup q11EdgeS004G017082F00AtanRatio = q11EdgeS004G017082F00AtanUp := by
  have hBridge1 : q11EdgeS004G017082F00AtanRatio = N3.frac (43655184282421108313) (1318598343157815566748) := rfl
  have hInt2 : 0 < (1318598343157815566748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36401822421 : Int)-1) * 1318598343157815566748 < (43655184282421108313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289059007656282411727 rfl
  have hInt4 : (43655184282421108313 : Int) * 1099511627776 ≤ (36401822421 : Int) * 1318598343157815566748 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1029539335501533155020 rfl
  have hBridge5 : (rup q11EdgeS004G017082F00AtanRatio) = N3.frac (36401822421) 1099511627776 := root129_rup_cert (36401822421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F00AtanUp = N3.frac (36401822421) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36401822421 : Int) * 1099511627776 = (36401822421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082F00AtanRatio) = q11EdgeS004G017082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082F00AtanH0 : Rat := ((1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G017082F00AtanH1 : Rat := ((7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G017082F00AtanH2 : Rat := ((298698047600786422664046431228338744846738644985626293916358775054277133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G017082F00AtanH3 : Rat := ((564708685281055514543891675967854774968748913679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G017082F00AtanH4 : Rat := ((830391136355090374366271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G017082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F00AtanP1 : Rat := ((82818292218575916025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G017082F00AtanP2 : Rat := ((6858869526001432122827289666167851800625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G017082F00AtanP3 : Rat := ((568039860693471887508210922850106823087541691228055042515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G017082F00AtanP4 : Rat := ((47044091174711110163235174155882576276529071971760945028681283909473054750390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G017082F00AtanP5 : Rat := ((3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G017082F00AtanP6 : Rat := ((322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G017082F00AtanH6_exact : hsum (-q11EdgeS004G017082F00AtanDown ^ 2) 6 0 = q11EdgeS004G017082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge8 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (-82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082F00AtanH5_exact : hsum (-q11EdgeS004G017082F00AtanDown ^ 2) 5 1 = q11EdgeS004G017082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge8 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (-82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-82818292218575916025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH6)) = q11EdgeS004G017082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F00AtanDown ^ 2) 5 0 q11EdgeS004G017082F00AtanH6 q11EdgeS004G017082F00AtanH5 q11EdgeS004G017082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c5a0b9817e105a44 : q11EdgeS004G017082F00AtanH4 = N3.frac (830391136355090374366271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanH4_exact : hsum (-q11EdgeS004G017082F00AtanDown ^ 2) 4 2 = q11EdgeS004G017082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge8 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (-82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F00AtanH4 = N3.frac (830391136355090374366271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c5a0b9817e105a44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-82818292218575916025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-82818292218575916025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH5) = N3.frac (-82818292218575916025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-82818292218575916025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830391136355090374366271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH5)) = N3.frac (830391136355090374366271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830391136355090374366271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830391136355090374366271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH5)) = q11EdgeS004G017082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F00AtanDown ^ 2) 4 1 q11EdgeS004G017082F00AtanH5 q11EdgeS004G017082F00AtanH4 q11EdgeS004G017082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b6953b2d4c02ecdc : q11EdgeS004G017082F00AtanH3 = N3.frac (564708685281055514543891675967854774968748913679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanH3_exact : hsum (-q11EdgeS004G017082F00AtanDown ^ 2) 3 3 = q11EdgeS004G017082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge8 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (-82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F00AtanH3 = N3.frac (564708685281055514543891675967854774968748913679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b6953b2d4c02ecdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F00AtanH4 = N3.frac (830391136355090374366271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c5a0b9817e105a44
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-82818292218575916025 : Int) * (830391136355090374366271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-68771575786371193598509704877899862688392775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH4) = N3.frac (-68771575786371193598509704877899862688392775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-68771575786371193598509704877899862688392775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564708685281055514543891675967854774968748913679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH4)) = N3.frac (564708685281055514543891675967854774968748913679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564708685281055514543891675967854774968748913679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564708685281055514543891675967854774968748913679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH4)) = q11EdgeS004G017082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F00AtanDown ^ 2) 3 2 q11EdgeS004G017082F00AtanH4 q11EdgeS004G017082F00AtanH3 q11EdgeS004G017082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13d4bab118f3a97f : q11EdgeS004G017082F00AtanH2 = N3.frac (298698047600786422664046431228338744846738644985626293916358775054277133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanH2_exact : hsum (-q11EdgeS004G017082F00AtanDown ^ 2) 2 4 = q11EdgeS004G017082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge8 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (-82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F00AtanH2 = N3.frac (298698047600786422664046431228338744846738644985626293916358775054277133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_13d4bab118f3a97f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F00AtanH3 = N3.frac (564708685281055514543891675967854774968748913679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b6953b2d4c02ecdc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-82818292218575916025 : Int) * (564708685281055514543891675967854774968748913679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-46768208915974275844286411306984012510002474300714750823611077805975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH3) = N3.frac (-46768208915974275844286411306984012510002474300714750823611077805975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-46768208915974275844286411306984012510002474300714750823611077805975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298698047600786422664046431228338744846738644985626293916358775054277133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH3)) = N3.frac (298698047600786422664046431228338744846738644985626293916358775054277133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298698047600786422664046431228338744846738644985626293916358775054277133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298698047600786422664046431228338744846738644985626293916358775054277133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH3)) = q11EdgeS004G017082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F00AtanDown ^ 2) 2 3 q11EdgeS004G017082F00AtanH3 q11EdgeS004G017082F00AtanH2 q11EdgeS004G017082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c456725c4b0e70de : q11EdgeS004G017082F00AtanH1 = N3.frac (7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanH1_exact : hsum (-q11EdgeS004G017082F00AtanDown ^ 2) 1 5 = q11EdgeS004G017082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge8 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (-82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F00AtanH1 = N3.frac (7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c456725c4b0e70de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F00AtanH2 = N3.frac (298698047600786422664046431228338744846738644985626293916358775054277133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_13d4bab118f3a97f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-82818292218575916025 : Int) * (298698047600786422664046431228338744846738644985626293916358775054277133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-4947532438264005750209472217440649276899400688395716354788672952060288687950475887937151265 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH2) = N3.frac (-4947532438264005750209472217440649276899400688395716354788672952060288687950475887937151265) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-4947532438264005750209472217440649276899400688395716354788672952060288687950475887937151265 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH2)) = N3.frac (7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH2)) = q11EdgeS004G017082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F00AtanDown ^ 2) 1 4 q11EdgeS004G017082F00AtanH2 q11EdgeS004G017082F00AtanH1 q11EdgeS004G017082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8ef036ca865f3f87 : q11EdgeS004G017082F00AtanH0 = N3.frac (1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanH0_exact : hsum (-q11EdgeS004G017082F00AtanDown ^ 2) 0 6 = q11EdgeS004G017082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge8 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (-82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F00AtanH0 = N3.frac (1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8ef036ca865f3f87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F00AtanH1 = N3.frac (7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c456725c4b0e70de
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-82818292218575916025 : Int) * (7523937436093996569097965792143621033969327782300904665996386427861732995237341990165899550431 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-623119649216715464515588705673556793710520423178612216262553221683846771635356669723389585196971319805591508556775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH1) = N3.frac (-623119649216715464515588705673556793710520423178612216262553221683846771635356669723389585196971319805591508556775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-623119649216715464515588705673556793710520423178612216262553221683846771635356669723389585196971319805591508556775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH1)) = N3.frac (1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F00AtanDown ^ 2)) * q11EdgeS004G017082F00AtanH1)) = q11EdgeS004G017082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F00AtanDown ^ 2) 0 5 q11EdgeS004G017082F00AtanH1 q11EdgeS004G017082F00AtanH0 q11EdgeS004G017082F00AtanH1_exact hBridge33
theorem q11EdgeS004G017082F00AtanP0_exact : (q11EdgeS004G017082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a518a73f4145aa69 : q11EdgeS004G017082F00AtanP1 = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanP1_exact : (q11EdgeS004G017082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G017082F00AtanP1 = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a518a73f4145aa69
  have hBridge2 : q11EdgeS004G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge10 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (82818292218575916025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F00AtanP0 * (q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82818292218575916025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (82818292218575916025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F00AtanP0 * (q11EdgeS004G017082F00AtanDown ^ 2)) = q11EdgeS004G017082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00AtanDown ^ 2) 0 q11EdgeS004G017082F00AtanP0 q11EdgeS004G017082F00AtanP1 q11EdgeS004G017082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e69ddd57e1d3d384 : q11EdgeS004G017082F00AtanP2 = N3.frac (6858869526001432122827289666167851800625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanP2_exact : (q11EdgeS004G017082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G017082F00AtanP2 = N3.frac (6858869526001432122827289666167851800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e69ddd57e1d3d384
  have hBridge2 : q11EdgeS004G017082F00AtanP1 = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a518a73f4145aa69
  have hBridge3 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge10 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82818292218575916025 : Int) * (82818292218575916025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6858869526001432122827289666167851800625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F00AtanP1 * (q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (6858869526001432122827289666167851800625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6858869526001432122827289666167851800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6858869526001432122827289666167851800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F00AtanP1 * (q11EdgeS004G017082F00AtanDown ^ 2)) = q11EdgeS004G017082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00AtanDown ^ 2) 1 q11EdgeS004G017082F00AtanP1 q11EdgeS004G017082F00AtanP2 q11EdgeS004G017082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_394a1cd16effe6f9 : q11EdgeS004G017082F00AtanP3 = N3.frac (568039860693471887508210922850106823087541691228055042515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanP3_exact : (q11EdgeS004G017082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G017082F00AtanP3 = N3.frac (568039860693471887508210922850106823087541691228055042515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_394a1cd16effe6f9
  have hBridge2 : q11EdgeS004G017082F00AtanP2 = N3.frac (6858869526001432122827289666167851800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e69ddd57e1d3d384
  have hBridge3 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge10 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6858869526001432122827289666167851800625 : Int) * (82818292218575916025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (568039860693471887508210922850106823087541691228055042515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F00AtanP2 * (q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (568039860693471887508210922850106823087541691228055042515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568039860693471887508210922850106823087541691228055042515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (568039860693471887508210922850106823087541691228055042515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F00AtanP2 * (q11EdgeS004G017082F00AtanDown ^ 2)) = q11EdgeS004G017082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00AtanDown ^ 2) 2 q11EdgeS004G017082F00AtanP2 q11EdgeS004G017082F00AtanP3 q11EdgeS004G017082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5cb3e2957552a1f : q11EdgeS004G017082F00AtanP4 = N3.frac (47044091174711110163235174155882576276529071971760945028681283909473054750390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanP4_exact : (q11EdgeS004G017082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G017082F00AtanP4 = N3.frac (47044091174711110163235174155882576276529071971760945028681283909473054750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d5cb3e2957552a1f
  have hBridge2 : q11EdgeS004G017082F00AtanP3 = N3.frac (568039860693471887508210922850106823087541691228055042515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_394a1cd16effe6f9
  have hBridge3 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge10 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568039860693471887508210922850106823087541691228055042515625 : Int) * (82818292218575916025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (47044091174711110163235174155882576276529071971760945028681283909473054750390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F00AtanP3 * (q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (47044091174711110163235174155882576276529071971760945028681283909473054750390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47044091174711110163235174155882576276529071971760945028681283909473054750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (47044091174711110163235174155882576276529071971760945028681283909473054750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F00AtanP3 * (q11EdgeS004G017082F00AtanDown ^ 2)) = q11EdgeS004G017082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00AtanDown ^ 2) 3 q11EdgeS004G017082F00AtanP3 q11EdgeS004G017082F00AtanP4 q11EdgeS004G017082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65b941e6472a0fcf : q11EdgeS004G017082F00AtanP5 = N3.frac (3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanP5_exact : (q11EdgeS004G017082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G017082F00AtanP5 = N3.frac (3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_65b941e6472a0fcf
  have hBridge2 : q11EdgeS004G017082F00AtanP4 = N3.frac (47044091174711110163235174155882576276529071971760945028681283909473054750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d5cb3e2957552a1f
  have hBridge3 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge10 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47044091174711110163235174155882576276529071971760945028681283909473054750390625 : Int) * (82818292218575916025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F00AtanP4 * (q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F00AtanP4 * (q11EdgeS004G017082F00AtanDown ^ 2)) = q11EdgeS004G017082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00AtanDown ^ 2) 4 q11EdgeS004G017082F00AtanP4 q11EdgeS004G017082F00AtanP5 q11EdgeS004G017082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac86786f13e1d385 : q11EdgeS004G017082F00AtanP6 = N3.frac (322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanP6_exact : (q11EdgeS004G017082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G017082F00AtanP6 = N3.frac (322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ac86786f13e1d385
  have hBridge2 : q11EdgeS004G017082F00AtanP5 = N3.frac (3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_65b941e6472a0fcf
  have hBridge3 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9100455605 : Int) * (9100455605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (82818292218575916025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F00AtanDown ^ 2) = (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanDown) := pow_two q11EdgeS004G017082F00AtanDown
  have hBridge10 : (q11EdgeS004G017082F00AtanDown ^ 2) = N3.frac (82818292218575916025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3896111290064553059219077536586552188404297681025589313352076437713322542736004012434108585947265625 : Int) * (82818292218575916025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F00AtanP5 * (q11EdgeS004G017082F00AtanDown ^ 2)) = N3.frac (322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F00AtanP5 * (q11EdgeS004G017082F00AtanDown ^ 2)) = q11EdgeS004G017082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F00AtanDown ^ 2) 5 q11EdgeS004G017082F00AtanP5 q11EdgeS004G017082F00AtanP6 q11EdgeS004G017082F00AtanP5_exact hBridge19
def q11EdgeS004G017082F00AtanSeries : QI := ⟨((15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895 : Rat) / (9009 * 2 ^ 494)), ((15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G017082F00AtanShifted : QI := ⟨((61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G017082F00AtanPositive : QI := ⟨((284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G017082F00AtanValue : QI := ⟨((1421363406255 : Rat) / 1099511627776), ((1421363406257 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dc94d853ab626f7e : q11EdgeS004G017082F00AtanSeries.lo = N3.frac (15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7fdcbf8da30f6b8 : q11EdgeS004G017082F00AtanSeries.hi = N3.frac (15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanSeries_exact : atser q11EdgeS004G017082F00AtanRatio = q11EdgeS004G017082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082F00AtanRatio q11EdgeS004G017082F00AtanDown q11EdgeS004G017082F00AtanUp q11EdgeS004G017082F00AtanH0 q11EdgeS004G017082F00AtanP6 q11EdgeS004G017082F00AtanSeries
    q11EdgeS004G017082F00AtanDown_exact q11EdgeS004G017082F00AtanUp_exact q11EdgeS004G017082F00AtanH0_exact q11EdgeS004G017082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F00AtanDown = N3.frac (9100455605) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G017082F00AtanUp = N3.frac (36401822421) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082F00AtanH0 = N3.frac (1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8ef036ca865f3f87
  have hBridge7 : q11EdgeS004G017082F00AtanP6 = N3.frac (322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ac86786f13e1d385
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9100455605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9100455605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G017082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (9100455605 : Int) * (1705976273732119165417320335631796716138805686728856046589247904849708977456337577937157017579505937372631483321607193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (15525161342282478127449975012480865641605988169797492124421262228424040746511345953910324918396498340893543155993584197145166765 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanH0) = N3.frac (15525161342282478127449975012480865641605988169797492124421262228424040746511345953910324918396498340893543155993584197145166765) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9100455605 : Int) * (322669283336658948269103021696691706127412235679037863902223210856242629343501190339743922396548515260553526328369140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2936437488102431027748963642122094646984221524330881109556214391197790085449002877951494432838354968357332374077522016309814453125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanP6) = N3.frac (2936437488102431027748963642122094646984221524330881109556214391197790085449002877951494432838354968357332374077522016309814453125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2936437488102431027748963642122094646984221524330881109556214391197790085449002877951494432838354968357332374077522016309814453125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2936437488102431027748963642122094646984221524330881109556214391197790085449002877951494432838354968357332374077522016309814453125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanP6) / (13 : Rat)) = N3.frac (2936437488102431027748963642122094646984221524330881109556214391197790085449002877951494432838354968357332374077522016309814453125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((15525161342282478127449975012480865641605988169797492124421262228424040746511345953910324918396498340893543155993584197145166765 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2936437488102431027748963642122094646984221524330881109556214391197790085449002877951494432838354968357332374077522016309814453125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanH0) - ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanP6) / (13 : Rat))) = N3.frac (15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((15525161342282478127449975012480865641605988169797492124421262228424040746511345953910324918396498340893543155993584197145166765 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2936437488102431027748963642122094646984221524330881109556214391197790085449002877951494432838354968357332374077522016309814453125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (15249624325299163560368489263876713713463251581112118285809273432745041458503050435417338586980082188210656537770067429401393052862593515194953674811145 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanH0) + ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanP6) / (13 : Rat))) = N3.frac (15249624325299163560368489263876713713463251581112118285809273432745041458503050435417338586980082188210656537770067429401393052862593515194953674811145) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36401822421 : Int) * 274877906944 - (9100455605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G017082F00AtanUp - q11EdgeS004G017082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((15249624325299163560368489263876713713463251581112118285809273432745041458503050435417338586980082188210656537770067429401393052862593515194953674811145 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanH0) + ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F00AtanUp - q11EdgeS004G017082F00AtanDown)) = N3.frac (15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G017082F00AtanSeries.lo = N3.frac (15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc94d853ab626f7e
  have hBridge52 : q11EdgeS004G017082F00AtanSeries.hi = N3.frac (15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7fdcbf8da30f6b8
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanH0) - ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanP6) / (13 : Rat))) = q11EdgeS004G017082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanH0) + ((q11EdgeS004G017082F00AtanDown * q11EdgeS004G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F00AtanUp - q11EdgeS004G017082F00AtanDown)) = q11EdgeS004G017082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c708b0d43aa98b01 : q11EdgeS004G017082F00AtanShifted.lo = N3.frac (61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4ae30d421d332d4 : q11EdgeS004G017082F00AtanShifted.hi = N3.frac (61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanShifted_exact : atanS q11EdgeS004G017082F00AtanReduced = q11EdgeS004G017082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082F00AtanReduced q11EdgeS004G017082F00AtanRatio q11EdgeS004G017082F00AtanIndex q11EdgeS004G017082F00AtanSeries q11EdgeS004G017082F00AtanShifted
    q11EdgeS004G017082F00AtanIndex_exact q11EdgeS004G017082F00AtanRatio_exact q11EdgeS004G017082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082F00AtanSeries.lo = N3.frac (15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc94d853ab626f7e
  have hBridge9 : q11EdgeS004G017082F00AtanSeries.hi = N3.frac (15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7fdcbf8da30f6b8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (15249624325299163556298586905366744309003187973130895105089142400022440240658137289217201528547764199369885253856107443258130382391148000589550842779895 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G017082F00AtanSeries.lo) = N3.frac (61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (15249624325718241324667953102402080637320085683511603406988924530669901951585826713600609108019804119466995479346829641059047580670799161663573798709001 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G017082F00AtanSeries.hi) = N3.frac (61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082F00AtanShifted.lo = N3.frac (61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c708b0d43aa98b01
  have hBridge21 : q11EdgeS004G017082F00AtanShifted.hi = N3.frac (61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4ae30d421d332d4
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G017082F00AtanSeries.lo) = q11EdgeS004G017082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G017082F00AtanSeries.hi) = q11EdgeS004G017082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2afe26e240bba3e9 : q11EdgeS004G017082F00AtanPositive.lo = N3.frac (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96b588b7d02ef188 : q11EdgeS004G017082F00AtanPositive.hi = N3.frac (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F00AtanPositive_exact : atanP q11EdgeS004G017082F00AtanMagnitude = q11EdgeS004G017082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082F00AtanMagnitude q11EdgeS004G017082F00AtanReduced q11EdgeS004G017082F00AtanShifted q11EdgeS004G017082F00AtanPositive
    q11EdgeS004G017082F00AtanReduced_exact q11EdgeS004G017082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F00AtanMagnitude = N3.frac (307690481667578891687) (87836416487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt7 : (1 : Int) * 87836416487500000000 < (307690481667578891687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219854065180078891686 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082F00AtanShifted.lo = N3.frac (61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c708b0d43aa98b01
  have hBridge24 : q11EdgeS004G017082F00AtanShifted.hi = N3.frac (61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4ae30d421d332d4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (61097672951750214362093654644117877319507923696670199248221392458800228744521439326277637614328403450294531223423717894765471133003119996583602915198090730235289155997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F00AtanShifted.hi) = N3.frac (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (61097672951550382509518863714984177416420761429836081680337770462553641327423438181221045508777116059882872526929210390042969967102680587654094395221455847755123246691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F00AtanShifted.lo) = N3.frac (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082F00AtanPositive.lo = N3.frac (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2afe26e240bba3e9
  have hBridge46 : q11EdgeS004G017082F00AtanPositive.hi = N3.frac (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96b588b7d02ef188
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F00AtanShifted.hi) = q11EdgeS004G017082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F00AtanShifted.lo) = q11EdgeS004G017082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082F00AtanValue_exact : atanI q11EdgeS004G017082F00AtanArgument = q11EdgeS004G017082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082F00AtanArgument q11EdgeS004G017082F00AtanMagnitude q11EdgeS004G017082F00AtanPositive q11EdgeS004G017082F00AtanValue
    q11EdgeS004G017082F00AtanMagnitude_exact q11EdgeS004G017082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F00AtanArgument = N3.frac (307690481667578891687) (87836416487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt7 : (0 : Int) * 87836416487500000000 ≤ (307690481667578891687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307690481667578891687 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F00AtanPositive.lo = N3.frac (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2afe26e240bba3e9
  have hBridge10 : q11EdgeS004G017082F00AtanPositive.hi = N3.frac (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96b588b7d02ef188
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1421363406255 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191736376275244406387069616498385166508005733830196239766762199741350636100951588953427920037292986742238232120744299166253764470356050983743983918517645503177601056768 rfl
  have hInt13 : (284033679271117049938088339613233855782835051650549604053586582217579588297005320128458564561585159197505270990451532540262444336698946416090343882330994908041718777443 : Int) * 1099511627776 < ((1421363406255 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27981066613792890585717957276666671370815521382840675062067058456031973235198945981445811857230444259159274304824077909254757505383856534415142609482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G017082F00AtanPositive.lo) = N3.frac (1421363406255) 1099511627776 := root129_rdn_cert (1421363406255 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1421363406257 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191736380100118557097484457404816472332975821478054792138865554201586370346780257101847239766756479373519347056656156288015730081774053207283556999581535917718963748863 rfl
  have hInt17 : (284033679271316881791761717756812742170786151786258980810864310489891360288247467564502069713817199262591298346418657199991933034727227710397395012186329328112680319389 : Int) * 1099511627776 ≤ (1421363406257 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27981062788918739875303116370235365545845433734982122689963703995796238989370277833026492127766951627878159368912220787492791893965854310875569528418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G017082F00AtanPositive.hi) = N3.frac (1421363406257) 1099511627776 := root129_rup_cert (1421363406257 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082F00AtanValue.lo = N3.frac (1421363406255) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082F00AtanValue.hi = N3.frac (1421363406257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1421363406255 : Int) * 1099511627776 = (1421363406255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082F00AtanPositive.lo) = q11EdgeS004G017082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1421363406257 : Int) * 1099511627776 = (1421363406257 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082F00AtanPositive.hi) = q11EdgeS004G017082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082F00 : EV := ⟨⟨((1041483941539 : Rat) / 1099511627776), ((130185492693 : Rat) / 137438953472)⟩, ⟨((2188298732413 : Rat) / 2199023255552), ((2188298732415 : Rat) / 2199023255552)⟩, ⟨((1421363406255 : Rat) / 1099511627776), ((1421363406257 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082F00AtU_exact : edge q11EdgeS004G017082F00U q11EdgeS004G017082Y = q11EdgeS004G017082F00 := by
  refine q11Edge082_exact q11EdgeS004G017082F00U q11EdgeS004G017082Y q11EdgeS004G017082F00LogArgument q11EdgeS004G017082F00AtanArgument q11EdgeS004G017082F00LogValue q11EdgeS004G017082F00AtanValue q11EdgeS004G017082F00
    q11EdgeS004G017082F00LogArgument_exact q11EdgeS004G017082F00AtanArgument_exact q11EdgeS004G017082F00LogValue_exact q11EdgeS004G017082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F00U = N3.frac (923071445002736675061) (354871197835153445000) := rfl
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
  have hInt17 : 0 < (354871197835153445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354871197835153444999 rfl
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (923071445002736675061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923071445002736675061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082F00LogValue.lo = N3.frac (2188298732413) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G017082F00LogValue.hi = N3.frac (2188298732415) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2188298732413 : Int) * (2199023255552 : Int) = (2188298732413 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.lo) = N3.frac (2188298732413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2188298732415 : Int) * (2199023255552 : Int) = (2188298732415 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.hi) = N3.frac (2188298732415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082F00AtanValue.lo = N3.frac (1421363406255) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082F00AtanValue.hi = N3.frac (1421363406257) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2188298732413 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-10724523139 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.lo) - (1 : Rat)) = N3.frac (-10724523139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (923071445002736675061 : Int) * (-10724523139 : Int) * (780370016765096983253368176640000 : Int) = (-9899501070882015390015618736479 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.lo) - (1 : Rat))) = N3.frac (-9899501070882015390015618736479) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1421363406255 : Int) * (2438656302390928072666775552 : Int) = (2340890027473234549299609375 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082F00AtanValue.lo) = N3.frac (2340890027473234549299609375) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9899501070882015390015618736479 : Int) * 2438656302390928072666775552 + (2340890027473234549299609375 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (739185307720553040385859381263521 : Int) * 780370016765096983253368176640000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F00AtanValue.lo)) = N3.frac (739185307720553040385859381263521) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2188298732415 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-10724523137 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.hi) - (1 : Rat)) = N3.frac (-10724523137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (923071445002736675061 : Int) * (-10724523137 : Int) * (780370016765096983253368176640000 : Int) = (-9899501069035872500010145386357 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.hi) - (1 : Rat))) = N3.frac (-9899501069035872500010145386357) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1421363406257 : Int) * (2438656302390928072666775552 : Int) = (2340890027476528414917890625 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082F00AtanValue.hi) = N3.frac (2340890027476528414917890625) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9899501069035872500010145386357 : Int) * 2438656302390928072666775552 + (2340890027476528414917890625 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (739185307723453220273714854613643 : Int) * 780370016765096983253368176640000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F00AtanValue.hi)) = N3.frac (739185307723453220273714854613643) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1041483941539 : Int) * 780370016765096983253368176640000 ≤ (739185307720553040385859381263521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 560017163285951321117384870199296 rfl
  have hInt80 : (739185307720553040385859381263521 : Int) * 1099511627776 < ((1041483941539 : Int)+1) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220352853479145662135983306440703 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F00AtanValue.lo))) = N3.frac (1041483941539) 1099511627776 := root129_rdn_cert (1041483941539 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1041483941544 : Int)-1) * 780370016765096983253368176640000 < (739185307723453220273714854613643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627318605564752025127540351827967 rfl
  have hInt84 : (739185307723453220273714854613643 : Int) * 1099511627776 ≤ (1041483941544 : Int) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153051411200344958125827824812032 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F00AtanValue.hi))) = N3.frac (1041483941544) 1099511627776 := root129_rup_cert (1041483941544 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082F00.g.lo = N3.frac (1041483941539) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1041483941539 : Int) * 1099511627776 = (1041483941539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F00AtanValue.lo))) = q11EdgeS004G017082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082F00.g.hi = N3.frac (130185492693) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1041483941544 : Int) * 137438953472 = (130185492693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F00AtanValue.hi))) = q11EdgeS004G017082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082F00.l.lo = N3.frac (2188298732413) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2188298732413 : Int) * 2199023255552 = (2188298732413 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.lo) = q11EdgeS004G017082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082F00.l.hi = N3.frac (2188298732415) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2188298732415 : Int) * 2199023255552 = (2188298732415 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F00LogValue.hi) = q11EdgeS004G017082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082F00.a.lo = N3.frac (1421363406255) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1421363406255 : Int) * 1099511627776 = (1421363406255 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082F00AtanValue.lo = q11EdgeS004G017082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082F00.a.hi = N3.frac (1421363406257) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1421363406257 : Int) * 1099511627776 = (1421363406257 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082F00AtanValue.hi = q11EdgeS004G017082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082F00_exact : edge (q11EdgeS004G017082X + frequencyEdge 0) q11EdgeS004G017082Y = q11EdgeS004G017082F00 := by
  rw [q11EdgeS004G017082F00U_exact]
  exact q11EdgeS004G017082F00AtU_exact

end Li2Lean.P0.Q11Data
end
