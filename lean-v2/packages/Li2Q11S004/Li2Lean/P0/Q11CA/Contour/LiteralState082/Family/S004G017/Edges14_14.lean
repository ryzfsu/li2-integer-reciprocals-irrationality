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
def q11EdgeS004G017082E0U : Rat := ((745635846085159952561 : Rat) / 354871197835153445000)
def q11EdgeS004G017082E0LogArgument : Rat := ((625409939519422399092440670732191770458721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082E0AtanArgument : Rat := ((745635846085159952561 : Rat) / 263509249462500000000)
theorem q11EdgeS004G017082E0U_exact : q11EdgeS004G017082X = q11EdgeS004G017082E0U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082E0U = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (745635846085159952561 : Int) * 354871197835153445000 = (745635846085159952561 : Int) * 354871197835153445000 := rfl
  have hBridge6 : q11EdgeS004G017082X = q11EdgeS004G017082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G017082E0LogArgument_exact : q11EdgeS004G017082E0U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082E0LogArgument := by
  have hBridge1 : q11EdgeS004G017082E0U = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (745635846085159952561 : Int) * (745635846085159952561 : Int) * (125933567052956615109128606695368025000000 : Int) = (555972814967132342553534420732191770458721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082E0U * q11EdgeS004G017082E0U) = N3.frac (555972814967132342553534420732191770458721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0U ^ 2) = (q11EdgeS004G017082E0U * q11EdgeS004G017082E0U) := pow_two q11EdgeS004G017082E0U
  have hBridge8 : (q11EdgeS004G017082E0U ^ 2) = N3.frac (555972814967132342553534420732191770458721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((555972814967132342553534420732191770458721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (625409939519422399092440670732191770458721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082E0U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (625409939519422399092440670732191770458721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082E0LogArgument = N3.frac (625409939519422399092440670732191770458721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (625409939519422399092440670732191770458721 : Int) * 125933567052956615109128606695368025000000 = (625409939519422399092440670732191770458721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082E0U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082E0AtanArgument_exact : q11EdgeS004G017082E0U / q11EdgeS004G017082Y = q11EdgeS004G017082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G017082E0U = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (745635846085159952561 : Int) * 70974239567030689 * (263509249462500000000 : Int) = (745635846085159952561 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082E0U / q11EdgeS004G017082Y) = N3.frac (745635846085159952561) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082E0AtanArgument = N3.frac (745635846085159952561) (263509249462500000000) := rfl
  have hInt10 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (745635846085159952561 : Int) * 263509249462500000000 = (745635846085159952561 : Int) * 263509249462500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082E0U / q11EdgeS004G017082Y) = q11EdgeS004G017082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082E0LogK : Int := 2
def q11EdgeS004G017082E0LogDown : Rat := ((1365095734045 : Rat) / 1099511627776)
def q11EdgeS004G017082E0LogUp : Rat := ((682547867023 : Rat) / 549755813888)
def q11EdgeS004G017082E0LogY : Rat := ((265584106269 : Rat) / 2464607361821)
theorem q11EdgeS004G017082E0LogK_exact : logRed q11EdgeS004G017082E0LogArgument = q11EdgeS004G017082E0LogK := by
  have hBridge1 : q11EdgeS004G017082E0LogArgument = N3.frac (625409939519422399092440670732191770458721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9020791578007580717351344284638630908319 : Int) * 625409939519422399092440670732191770458721 + (44798959064239280768433517549843161048621 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082E0LogArgument.num = (625409939519422399092440670732191770458721 : Int) ∧ q11EdgeS004G017082E0LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (-9020791578007580717351344284638630908319) (44798959064239280768433517549843161048621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 625409939519422399092440670732191770458721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (625409939519422399092440670732191770458721 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 625409939519422399092440670732191770458721 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (503734268211826460436514426781472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (625409939519422399092440670732191770458721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (625409939519422399092440670732191770458721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082E0LogArgument / pow2z (2 : Int)) = N3.frac (625409939519422399092440670732191770458721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (503734268211826460436514426781472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503734268211826460436514426781472099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (625409939519422399092440670732191770458721 : Int) * 3 ≤ (4 : Int) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138707254289038644468735694929313088623837 rfl
  have hBridge42 : (q11EdgeS004G017082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (503734268211826460436514426781472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503734268211826460436514426781472099999999 rfl
  have hInt45 : (2 : Int) * 503734268211826460436514426781472100000000 ≤ (625409939519422399092440670732191770458721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 868761282134614276404293158633631111376163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G017082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 625409939519422399092440670732191770458721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G017082E0LogDown_exact : rdn (q11EdgeS004G017082E0LogArgument / pow2z q11EdgeS004G017082E0LogK) = q11EdgeS004G017082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G017082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogArgument = N3.frac (625409939519422399092440670732191770458721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (503734268211826460436514426781472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (625409939519422399092440670732191770458721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (625409939519422399092440670732191770458721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E0LogArgument / pow2z q11EdgeS004G017082E0LogK) = N3.frac (625409939519422399092440670732191770458721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (503734268211826460436514426781472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1365095734045 : Int) * 503734268211826460436514426781472100000000 ≤ (625409939519422399092440670732191770458721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45681633706734424971352146072032425034496 rfl
  have hInt18 : (625409939519422399092440670732191770458721 : Int) * 1099511627776 < ((1365095734045 : Int)+1) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458052634505092035465162280709439674965503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082E0LogArgument / pow2z q11EdgeS004G017082E0LogK)) = N3.frac (1365095734045) 1099511627776 := root129_rdn_cert (1365095734045 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082E0LogDown = N3.frac (1365095734045) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1365095734045 : Int) * 1099511627776 = (1365095734045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082E0LogArgument / pow2z q11EdgeS004G017082E0LogK)) = q11EdgeS004G017082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082E0LogUp_exact : rup (q11EdgeS004G017082E0LogArgument / pow2z q11EdgeS004G017082E0LogK) = q11EdgeS004G017082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G017082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogArgument = N3.frac (625409939519422399092440670732191770458721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (503734268211826460436514426781472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (625409939519422399092440670732191770458721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (625409939519422399092440670732191770458721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E0LogArgument / pow2z q11EdgeS004G017082E0LogK) = N3.frac (625409939519422399092440670732191770458721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (503734268211826460436514426781472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1365095734046 : Int)-1) * 503734268211826460436514426781472100000000 < (625409939519422399092440670732191770458721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45681633706734424971352146072032425034495 rfl
  have hInt18 : (625409939519422399092440670732191770458721 : Int) * 1099511627776 ≤ (1365095734046 : Int) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458052634505092035465162280709439674965504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082E0LogArgument / pow2z q11EdgeS004G017082E0LogK)) = N3.frac (1365095734046) 1099511627776 := root129_rup_cert (1365095734046 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082E0LogUp = N3.frac (682547867023) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1365095734046 : Int) * 549755813888 = (682547867023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082E0LogArgument / pow2z q11EdgeS004G017082E0LogK)) = q11EdgeS004G017082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082E0LogY_exact : logCoordinate q11EdgeS004G017082E0LogDown = q11EdgeS004G017082E0LogY := by
  have hBridge1 : q11EdgeS004G017082E0LogDown = N3.frac (1365095734045) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1365095734045 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (265584106269 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082E0LogDown - (1 : Rat)) = N3.frac (265584106269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1365095734045 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2464607361821 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082E0LogDown + (1 : Rat)) = N3.frac (2464607361821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265584106269 : Int) * 1099511627776 * (2464607361821 : Int) = (265584106269 : Int) * 1099511627776 * (2464607361821 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082E0LogDown - (1 : Rat)) / (q11EdgeS004G017082E0LogDown + (1 : Rat))) = N3.frac (265584106269) (2464607361821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082E0LogDown = ((q11EdgeS004G017082E0LogDown - (1 : Rat)) / (q11EdgeS004G017082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082E0LogDown = N3.frac (265584106269) (2464607361821) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt23 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265584106269 : Int) * 2464607361821 = (265584106269 : Int) * 2464607361821 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082E0LogDown = q11EdgeS004G017082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082E0LogH0 : Rat := ((3196153865023717559944225067577971553755233391532949952343985522964349662798296891960286992881121030770232643729842571737101292 : Rat) / 3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385)
def q11EdgeS004G017082E0LogH1 : Rat := ((527816723724204021851543173007813646840941292785882908423111582147486406506576341862971277679163197761 : Rat) / 1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955)
def q11EdgeS004G017082E0LogH2 : Rat := ((17401915846428966288952021266019316139045498251996619950543822837983607864672 : Rat) / 86287359224527829580893713810040569610441234308890106210515279670643064514585)
def q11EdgeS004G017082E0LogH3 : Rat := ((409567365036938127639891601287628409258095934639591 : Rat) / 2841068406898475791529153512350566530192497057033437)
def q11EdgeS004G017082E0LogH4 : Rat := ((67451998184889297058699700 : Rat) / 601354655346284691235168059)
def q11EdgeS004G017082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082E0LogP1 : Rat := ((70534917502703485100361 : Rat) / 6074289447942269608436041)
def q11EdgeS004G017082E0LogP2 : Rat := ((4975174587113186447040193542122873926242330321 : Rat) / 36896992297382802487391604056500864028473987753681)
def q11EdgeS004G017082E0LogP3 : Rat := ((350923529063575479572053360276712649900030776096964513999475198345881 : Rat) / 224123010972799557352970685220884596390756452750363912235104622521150816921)
def q11EdgeS004G017082E0LogP4 : Rat := ((24752362172256865238827195728456055315943589828506506954714068987620179595918944476475963041 : Rat) / 1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761)
def q11EdgeS004G017082E0LogP5 : Rat := ((1745905823817176420760729718753062257563398752416947539774867624864304598412381104236734515863990923045502011757801 : Rat) / 8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201)
def q11EdgeS004G017082E0LogP6 : Rat := ((123147323250434104302626591532041413357268799842497186627346450104110203584039696382142339476721469192686807392636185550444166038509666161 : Rat) / 50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241)
theorem q11EdgeS004G017082E0LogH6_exact : hsum (q11EdgeS004G017082E0LogY ^ 2) 6 0 = q11EdgeS004G017082E0LogH6 := by
  have hBridge1 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt2 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge6 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge8 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082E0LogH5_exact : hsum (q11EdgeS004G017082E0LogY ^ 2) 5 1 = q11EdgeS004G017082E0LogH5 := by
  have hBridge1 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt2 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge6 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge8 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70534917502703485100361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6074289447942269608436041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH6)) = q11EdgeS004G017082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 5 0 q11EdgeS004G017082E0LogH6 q11EdgeS004G017082E0LogH5 q11EdgeS004G017082E0LogH6_exact hBridge32
theorem q11EdgeS004G017082E0LogH4_exact : hsum (q11EdgeS004G017082E0LogY ^ 2) 4 2 = q11EdgeS004G017082E0LogH4 := by
  have hBridge1 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt2 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge6 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge8 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogH4 = N3.frac (67451998184889297058699700) (601354655346284691235168059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66817183927364965692796451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70534917502703485100361 : Int) * (1 : Int) * (66817183927364965692796451 : Int) = (70534917502703485100361 : Int) * 6074289447942269608436041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH5) = N3.frac (70534917502703485100361) (66817183927364965692796451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66817183927364965692796451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (601354655346284691235168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66817183927364965692796451 + (70534917502703485100361 : Int) * 9) * (601354655346284691235168059 : Int) = (67451998184889297058699700 : Int) * 9 * 66817183927364965692796451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH5)) = N3.frac (67451998184889297058699700) (601354655346284691235168059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (601354655346284691235168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (601354655346284691235168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67451998184889297058699700 : Int) * 601354655346284691235168059 = (67451998184889297058699700 : Int) * 601354655346284691235168059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH5)) = q11EdgeS004G017082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 4 1 q11EdgeS004G017082E0LogH5 q11EdgeS004G017082E0LogH4 q11EdgeS004G017082E0LogH5_exact hBridge32
theorem q11EdgeS004G017082E0LogH3_exact : hsum (q11EdgeS004G017082E0LogY ^ 2) 3 3 = q11EdgeS004G017082E0LogH3 := by
  have hBridge1 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt2 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge6 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge8 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogH3 = N3.frac (409567365036938127639891601287628409258095934639591) (2841068406898475791529153512350566530192497057033437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E0LogH4 = N3.frac (67451998184889297058699700) (601354655346284691235168059) := rfl
  have hInt19 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (601354655346284691235168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (405866915271210827361307644621509504313213865290491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70534917502703485100361 : Int) * (67451998184889297058699700 : Int) * (405866915271210827361307644621509504313213865290491 : Int) = (528635680818185754083422380874129277840295621300 : Int) * 6074289447942269608436041 * 601354655346284691235168059 := rfl
  have hBridge23 : ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH4) = N3.frac (528635680818185754083422380874129277840295621300) (405866915271210827361307644621509504313213865290491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (405866915271210827361307644621509504313213865290491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2841068406898475791529153512350566530192497057033437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 405866915271210827361307644621509504313213865290491 + (528635680818185754083422380874129277840295621300 : Int) * 7) * (2841068406898475791529153512350566530192497057033437 : Int) = (409567365036938127639891601287628409258095934639591 : Int) * 7 * 405866915271210827361307644621509504313213865290491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH4)) = N3.frac (409567365036938127639891601287628409258095934639591) (2841068406898475791529153512350566530192497057033437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2841068406898475791529153512350566530192497057033437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2841068406898475791529153512350566530192497057033437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409567365036938127639891601287628409258095934639591 : Int) * 2841068406898475791529153512350566530192497057033437 = (409567365036938127639891601287628409258095934639591 : Int) * 2841068406898475791529153512350566530192497057033437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH4)) = q11EdgeS004G017082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 3 2 q11EdgeS004G017082E0LogH4 q11EdgeS004G017082E0LogH3 q11EdgeS004G017082E0LogH4_exact hBridge32
theorem q11EdgeS004G017082E0LogH2_exact : hsum (q11EdgeS004G017082E0LogY ^ 2) 2 4 = q11EdgeS004G017082E0LogH2 := by
  have hBridge1 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt2 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge6 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge8 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogH2 = N3.frac (17401915846428966288952021266019316139045498251996619950543822837983607864672) (86287359224527829580893713810040569610441234308890106210515279670643064514585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E0LogH3 = N3.frac (409567365036938127639891601287628409258095934639591) (2841068406898475791529153512350566530192497057033437) := rfl
  have hInt19 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2841068406898475791529153512350566530192497057033437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17257471844905565916178742762008113922088246861778021242103055934128612902917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70534917502703485100361 : Int) * (409567365036938127639891601287628409258095934639591 : Int) * (17257471844905565916178742762008113922088246861778021242103055934128612902917 : Int) = (28888800304680074554655700802240443391450278043719741688153380770998992351 : Int) * 6074289447942269608436041 * 2841068406898475791529153512350566530192497057033437 := rfl
  have hBridge23 : ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH3) = N3.frac (28888800304680074554655700802240443391450278043719741688153380770998992351) (17257471844905565916178742762008113922088246861778021242103055934128612902917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17257471844905565916178742762008113922088246861778021242103055934128612902917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86287359224527829580893713810040569610441234308890106210515279670643064514585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17257471844905565916178742762008113922088246861778021242103055934128612902917 + (28888800304680074554655700802240443391450278043719741688153380770998992351 : Int) * 5) * (86287359224527829580893713810040569610441234308890106210515279670643064514585 : Int) = (17401915846428966288952021266019316139045498251996619950543822837983607864672 : Int) * 5 * 17257471844905565916178742762008113922088246861778021242103055934128612902917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH3)) = N3.frac (17401915846428966288952021266019316139045498251996619950543822837983607864672) (86287359224527829580893713810040569610441234308890106210515279670643064514585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86287359224527829580893713810040569610441234308890106210515279670643064514585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86287359224527829580893713810040569610441234308890106210515279670643064514585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17401915846428966288952021266019316139045498251996619950543822837983607864672 : Int) * 86287359224527829580893713810040569610441234308890106210515279670643064514585 = (17401915846428966288952021266019316139045498251996619950543822837983607864672 : Int) * 86287359224527829580893713810040569610441234308890106210515279670643064514585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH3)) = q11EdgeS004G017082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 2 3 q11EdgeS004G017082E0LogH3 q11EdgeS004G017082E0LogH2 q11EdgeS004G017082E0LogH3_exact hBridge32
theorem q11EdgeS004G017082E0LogH1_exact : hsum (q11EdgeS004G017082E0LogY ^ 2) 1 5 = q11EdgeS004G017082E0LogH1 := by
  have hBridge1 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt2 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge6 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge8 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogH1 = N3.frac (527816723724204021851543173007813646840941292785882908423111582147486406506576341862971277679163197761) (1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E0LogH2 = N3.frac (17401915846428966288952021266019316139045498251996619950543822837983607864672) (86287359224527829580893713810040569610441234308890106210515279670643064514585) := rfl
  have hInt19 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86287359224527829580893713810040569610441234308890106210515279670643064514585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (524134395628353454970512966992869457966305680430516585010022561278984151340090345655438590726684157985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70534917502703485100361 : Int) * (17401915846428966288952021266019316139045498251996619950543822837983607864672 : Int) * (524134395628353454970512966992869457966305680430516585010022561278984151340090345655438590726684157985 : Int) = (1227442698616855627010068671648062958211870785122107804363006956167418388828665402510895650826346592 : Int) * 6074289447942269608436041 * 86287359224527829580893713810040569610441234308890106210515279670643064514585 := rfl
  have hBridge23 : ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH2) = N3.frac (1227442698616855627010068671648062958211870785122107804363006956167418388828665402510895650826346592) (524134395628353454970512966992869457966305680430516585010022561278984151340090345655438590726684157985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (524134395628353454970512966992869457966305680430516585010022561278984151340090345655438590726684157985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 524134395628353454970512966992869457966305680430516585010022561278984151340090345655438590726684157985 + (1227442698616855627010068671648062958211870785122107804363006956167418388828665402510895650826346592 : Int) * 3) * (1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955 : Int) = (527816723724204021851543173007813646840941292785882908423111582147486406506576341862971277679163197761 : Int) * 3 * 524134395628353454970512966992869457966305680430516585010022561278984151340090345655438590726684157985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH2)) = N3.frac (527816723724204021851543173007813646840941292785882908423111582147486406506576341862971277679163197761) (1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (527816723724204021851543173007813646840941292785882908423111582147486406506576341862971277679163197761 : Int) * 1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955 = (527816723724204021851543173007813646840941292785882908423111582147486406506576341862971277679163197761 : Int) * 1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH2)) = q11EdgeS004G017082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 1 4 q11EdgeS004G017082E0LogH2 q11EdgeS004G017082E0LogH1 q11EdgeS004G017082E0LogH2_exact hBridge32
theorem q11EdgeS004G017082E0LogH0_exact : hsum (q11EdgeS004G017082E0LogY ^ 2) 0 6 = q11EdgeS004G017082E0LogH0 := by
  have hBridge1 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt2 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge6 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge8 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E0LogH0 = N3.frac (3196153865023717559944225067577971553755233391532949952343985522964349662798296891960286992881121030770232643729842571737101292) (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E0LogH1 = N3.frac (527816723724204021851543173007813646840941292785882908423111582147486406506576341862971277679163197761) (1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955) := rfl
  have hInt19 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70534917502703485100361 : Int) * (527816723724204021851543173007813646840941292785882908423111582147486406506576341862971277679163197761 : Int) * (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 : Int) = (12409836354811322694258846291831507155807227724087521230605060760009892301075574754784930053652430257818144211452464925163907 : Int) * 6074289447942269608436041 * 1572403186885060364911538900978608373898917041291549755030067683836952454020271036966315772180052473955 := rfl
  have hBridge23 : ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH1) = N3.frac (12409836354811322694258846291831507155807227724087521230605060760009892301075574754784930053652430257818144211452464925163907) (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 + (12409836354811322694258846291831507155807227724087521230605060760009892301075574754784930053652430257818144211452464925163907 : Int) * 1) * (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 : Int) = (3196153865023717559944225067577971553755233391532949952343985522964349662798296891960286992881121030770232643729842571737101292 : Int) * 1 * 3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH1)) = N3.frac (3196153865023717559944225067577971553755233391532949952343985522964349662798296891960286992881121030770232643729842571737101292) (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3196153865023717559944225067577971553755233391532949952343985522964349662798296891960286992881121030770232643729842571737101292 : Int) * 3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 = (3196153865023717559944225067577971553755233391532949952343985522964349662798296891960286992881121030770232643729842571737101292 : Int) * 3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082E0LogY ^ 2) * q11EdgeS004G017082E0LogH1)) = q11EdgeS004G017082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 0 5 q11EdgeS004G017082E0LogH1 q11EdgeS004G017082E0LogH0 q11EdgeS004G017082E0LogH1_exact hBridge32
theorem q11EdgeS004G017082E0LogP0_exact : (q11EdgeS004G017082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082E0LogP0 := by
  have hBridge1 : q11EdgeS004G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082E0LogP1_exact : (q11EdgeS004G017082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082E0LogP1 := by
  have hBridge1 : q11EdgeS004G017082E0LogP1 = N3.frac (70534917502703485100361) (6074289447942269608436041) := rfl
  have hBridge2 : q11EdgeS004G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt4 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge8 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge10 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (70534917502703485100361 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 1 * 6074289447942269608436041 := rfl
  have hBridge15 : (q11EdgeS004G017082E0LogP0 * (q11EdgeS004G017082E0LogY ^ 2)) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70534917502703485100361 : Int) * 6074289447942269608436041 = (70534917502703485100361 : Int) * 6074289447942269608436041 := rfl
  have hBridge19 : (q11EdgeS004G017082E0LogP0 * (q11EdgeS004G017082E0LogY ^ 2)) = q11EdgeS004G017082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 0 q11EdgeS004G017082E0LogP0 q11EdgeS004G017082E0LogP1 q11EdgeS004G017082E0LogP0_exact hBridge19
theorem q11EdgeS004G017082E0LogP2_exact : (q11EdgeS004G017082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082E0LogP2 := by
  have hBridge1 : q11EdgeS004G017082E0LogP2 = N3.frac (4975174587113186447040193542122873926242330321) (36896992297382802487391604056500864028473987753681) := rfl
  have hBridge2 : q11EdgeS004G017082E0LogP1 = N3.frac (70534917502703485100361) (6074289447942269608436041) := rfl
  have hBridge3 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt4 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge8 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge10 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge9.trans hBridge8
  have hInt11 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36896992297382802487391604056500864028473987753681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70534917502703485100361 : Int) * (70534917502703485100361 : Int) * (36896992297382802487391604056500864028473987753681 : Int) = (4975174587113186447040193542122873926242330321 : Int) * 6074289447942269608436041 * 6074289447942269608436041 := rfl
  have hBridge15 : (q11EdgeS004G017082E0LogP1 * (q11EdgeS004G017082E0LogY ^ 2)) = N3.frac (4975174587113186447040193542122873926242330321) (36896992297382802487391604056500864028473987753681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36896992297382802487391604056500864028473987753681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36896992297382802487391604056500864028473987753681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4975174587113186447040193542122873926242330321 : Int) * 36896992297382802487391604056500864028473987753681 = (4975174587113186447040193542122873926242330321 : Int) * 36896992297382802487391604056500864028473987753681 := rfl
  have hBridge19 : (q11EdgeS004G017082E0LogP1 * (q11EdgeS004G017082E0LogY ^ 2)) = q11EdgeS004G017082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 1 q11EdgeS004G017082E0LogP1 q11EdgeS004G017082E0LogP2 q11EdgeS004G017082E0LogP1_exact hBridge19
theorem q11EdgeS004G017082E0LogP3_exact : (q11EdgeS004G017082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082E0LogP3 := by
  have hBridge1 : q11EdgeS004G017082E0LogP3 = N3.frac (350923529063575479572053360276712649900030776096964513999475198345881) (224123010972799557352970685220884596390756452750363912235104622521150816921) := rfl
  have hBridge2 : q11EdgeS004G017082E0LogP2 = N3.frac (4975174587113186447040193542122873926242330321) (36896992297382802487391604056500864028473987753681) := rfl
  have hBridge3 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt4 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge8 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge10 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge9.trans hBridge8
  have hInt11 : (36896992297382802487391604056500864028473987753681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224123010972799557352970685220884596390756452750363912235104622521150816921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4975174587113186447040193542122873926242330321 : Int) * (70534917502703485100361 : Int) * (224123010972799557352970685220884596390756452750363912235104622521150816921 : Int) = (350923529063575479572053360276712649900030776096964513999475198345881 : Int) * 36896992297382802487391604056500864028473987753681 * 6074289447942269608436041 := rfl
  have hBridge15 : (q11EdgeS004G017082E0LogP2 * (q11EdgeS004G017082E0LogY ^ 2)) = N3.frac (350923529063575479572053360276712649900030776096964513999475198345881) (224123010972799557352970685220884596390756452750363912235104622521150816921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224123010972799557352970685220884596390756452750363912235104622521150816921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224123010972799557352970685220884596390756452750363912235104622521150816921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (350923529063575479572053360276712649900030776096964513999475198345881 : Int) * 224123010972799557352970685220884596390756452750363912235104622521150816921 = (350923529063575479572053360276712649900030776096964513999475198345881 : Int) * 224123010972799557352970685220884596390756452750363912235104622521150816921 := rfl
  have hBridge19 : (q11EdgeS004G017082E0LogP2 * (q11EdgeS004G017082E0LogY ^ 2)) = q11EdgeS004G017082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 2 q11EdgeS004G017082E0LogP2 q11EdgeS004G017082E0LogP3 q11EdgeS004G017082E0LogP2_exact hBridge19
theorem q11EdgeS004G017082E0LogP4_exact : (q11EdgeS004G017082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082E0LogP4 := by
  have hBridge1 : q11EdgeS004G017082E0LogP4 = N3.frac (24752362172256865238827195728456055315943589828506506954714068987620179595918944476475963041) (1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761) := rfl
  have hBridge2 : q11EdgeS004G017082E0LogP3 = N3.frac (350923529063575479572053360276712649900030776096964513999475198345881) (224123010972799557352970685220884596390756452750363912235104622521150816921) := rfl
  have hBridge3 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt4 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge8 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge10 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge9.trans hBridge8
  have hInt11 : (224123010972799557352970685220884596390756452750363912235104622521150816921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (350923529063575479572053360276712649900030776096964513999475198345881 : Int) * (70534917502703485100361 : Int) * (1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761 : Int) = (24752362172256865238827195728456055315943589828506506954714068987620179595918944476475963041 : Int) * 224123010972799557352970685220884596390756452750363912235104622521150816921 * 6074289447942269608436041 := rfl
  have hBridge15 : (q11EdgeS004G017082E0LogP3 * (q11EdgeS004G017082E0LogY ^ 2)) = N3.frac (24752362172256865238827195728456055315943589828506506954714068987620179595918944476475963041) (1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24752362172256865238827195728456055315943589828506506954714068987620179595918944476475963041 : Int) * 1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761 = (24752362172256865238827195728456055315943589828506506954714068987620179595918944476475963041 : Int) * 1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761 := rfl
  have hBridge19 : (q11EdgeS004G017082E0LogP3 * (q11EdgeS004G017082E0LogY ^ 2)) = q11EdgeS004G017082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 3 q11EdgeS004G017082E0LogP3 q11EdgeS004G017082E0LogP4 q11EdgeS004G017082E0LogP3_exact hBridge19
theorem q11EdgeS004G017082E0LogP5_exact : (q11EdgeS004G017082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082E0LogP5 := by
  have hBridge1 : q11EdgeS004G017082E0LogP5 = N3.frac (1745905823817176420760729718753062257563398752416947539774867624864304598412381104236734515863990923045502011757801) (8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201) := rfl
  have hBridge2 : q11EdgeS004G017082E0LogP4 = N3.frac (24752362172256865238827195728456055315943589828506506954714068987620179595918944476475963041) (1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761) := rfl
  have hBridge3 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt4 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge8 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge10 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge9.trans hBridge8
  have hInt11 : (1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24752362172256865238827195728456055315943589828506506954714068987620179595918944476475963041 : Int) * (70534917502703485100361 : Int) * (8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201 : Int) = (1745905823817176420760729718753062257563398752416947539774867624864304598412381104236734515863990923045502011757801 : Int) * 1361388040593125857066267446734725864847547221897445675350707951373984808675559339364775560329049761 * 6074289447942269608436041 := rfl
  have hBridge15 : (q11EdgeS004G017082E0LogP4 * (q11EdgeS004G017082E0LogY ^ 2)) = N3.frac (1745905823817176420760729718753062257563398752416947539774867624864304598412381104236734515863990923045502011757801) (8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1745905823817176420760729718753062257563398752416947539774867624864304598412381104236734515863990923045502011757801 : Int) * 8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201 = (1745905823817176420760729718753062257563398752416947539774867624864304598412381104236734515863990923045502011757801 : Int) * 8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201 := rfl
  have hBridge19 : (q11EdgeS004G017082E0LogP4 * (q11EdgeS004G017082E0LogY ^ 2)) = q11EdgeS004G017082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 4 q11EdgeS004G017082E0LogP4 q11EdgeS004G017082E0LogP5 q11EdgeS004G017082E0LogP4_exact hBridge19
theorem q11EdgeS004G017082E0LogP6_exact : (q11EdgeS004G017082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082E0LogP6 := by
  have hBridge1 : q11EdgeS004G017082E0LogP6 = N3.frac (123147323250434104302626591532041413357268799842497186627346450104110203584039696382142339476721469192686807392636185550444166038509666161) (50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241) := rfl
  have hBridge2 : q11EdgeS004G017082E0LogP5 = N3.frac (1745905823817176420760729718753062257563398752416947539774867624864304598412381104236734515863990923045502011757801) (8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201) := rfl
  have hBridge3 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hInt4 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge8 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge10 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge9.trans hBridge8
  have hInt11 : (8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1745905823817176420760729718753062257563398752416947539774867624864304598412381104236734515863990923045502011757801 : Int) * (70534917502703485100361 : Int) * (50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241 : Int) = (123147323250434104302626591532041413357268799842497186627346450104110203584039696382142339476721469192686807392636185550444166038509666161 : Int) * 8269465009529626590259652522821142978180327698204837483411377823907376027265509914819485877473944416915362336411402874836201 * 6074289447942269608436041 := rfl
  have hBridge15 : (q11EdgeS004G017082E0LogP5 * (q11EdgeS004G017082E0LogY ^ 2)) = N3.frac (123147323250434104302626591532041413357268799842497186627346450104110203584039696382142339476721469192686807392636185550444166038509666161) (50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123147323250434104302626591532041413357268799842497186627346450104110203584039696382142339476721469192686807392636185550444166038509666161 : Int) * 50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241 = (123147323250434104302626591532041413357268799842497186627346450104110203584039696382142339476721469192686807392636185550444166038509666161 : Int) * 50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241 := rfl
  have hBridge19 : (q11EdgeS004G017082E0LogP5 * (q11EdgeS004G017082E0LogY ^ 2)) = q11EdgeS004G017082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0LogY ^ 2) 5 q11EdgeS004G017082E0LogP5 q11EdgeS004G017082E0LogP6 q11EdgeS004G017082E0LogP5_exact hBridge19
def q11EdgeS004G017082E0LogPositive : QI := ⟨((1762135406105 : Rat) / 1099511627776), ((440533851527 : Rat) / 274877906944)⟩
theorem q11EdgeS004G017082E0LogPositive_exact : logPos q11EdgeS004G017082E0LogArgument q11EdgeS004G017082E0LogK = q11EdgeS004G017082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082E0LogArgument q11EdgeS004G017082E0LogK q11EdgeS004G017082E0LogDown q11EdgeS004G017082E0LogUp q11EdgeS004G017082E0LogY q11EdgeS004G017082E0LogH0 q11EdgeS004G017082E0LogP6 q11EdgeS004G017082E0LogPositive
    q11EdgeS004G017082E0LogDown_exact q11EdgeS004G017082E0LogUp_exact q11EdgeS004G017082E0LogY_exact q11EdgeS004G017082E0LogH0_exact q11EdgeS004G017082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E0LogDown = N3.frac (1365095734045) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082E0LogUp = N3.frac (682547867023) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G017082E0LogY = N3.frac (265584106269) (2464607361821) := rfl
  have hBridge7 : q11EdgeS004G017082E0LogH0 = N3.frac (3196153865023717559944225067577971553755233391532949952343985522964349662798296891960286992881121030770232643729842571737101292) (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385) := rfl
  have hBridge8 : q11EdgeS004G017082E0LogP6 = N3.frac (123147323250434104302626591532041413357268799842497186627346450104110203584039696382142339476721469192686807392636185550444166038509666161) (50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1365095734045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1365095734044 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2464607361821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2464607361820 rfl
  have hInt15 : (0 : Int) * 2464607361821 ≤ (265584106269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265584106269 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G017082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265584106269 : Int) * (3196153865023717559944225067577971553755233391532949952343985522964349662798296891960286992881121030770232643729842571737101292 : Int) * (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 : Int) = (848847667740534086645668448060481703575988951071784264958383536773961380743097197666593272445078094319932285374199326098866565464545199548 : Int) * 2464607361821 * 3183744028668906237249966221286140046599426163808862431113380462204339770497221317205502062827468600512414499518390106811937385 := rfl
  have hBridge21 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0) = N3.frac (848847667740534086645668448060481703575988951071784264958383536773961380743097197666593272445078094319932285374199326098866565464545199548) (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (848847667740534086645668448060481703575988951071784264958383536773961380743097197666593272445078094319932285374199326098866565464545199548 : Int) * (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 : Int) = (1697695335481068173291336896120963407151977902143568529916767073547922761486194395333186544890156188639864570748398652197733130929090399096 : Int) * 1 * 7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) = N3.frac (1697695335481068173291336896120963407151977902143568529916767073547922761486194395333186544890156188639864570748398652197733130929090399096) (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (123799998120045961029889505454838868405308256039694142408890247030593832203618509004613932901444711221112829158563604743877216125741584076729872820579108288518861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (265584106269 : Int) * (123147323250434104302626591532041413357268799842497186627346450104110203584039696382142339476721469192686807392636185550444166038509666161 : Int) * (123799998120045961029889505454838868405308256039694142408890247030593832203618509004613932901444711221112829158563604743877216125741584076729872820579108288518861 : Int) = (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309 : Int) * 2464607361821 * 50231124047513630787569823613070042769777214394072829108683512664541079533856947977896337465167466146430266809685291568487525810003991701425659920241 := rfl
  have hBridge31 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) = N3.frac (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309) (123799998120045961029889505454838868405308256039694142408890247030593832203618509004613932901444711221112829158563604743877216125741584076729872820579108288518861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2464607361821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (265584106269 : Int) * (265584106269 : Int) * (6074289447942269608436041 : Int) = (70534917502703485100361 : Int) * 2464607361821 * 2464607361821 := rfl
  have hBridge36 : (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) = N3.frac (70534917502703485100361) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G017082E0LogY ^ 2) = (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogY) := pow_two q11EdgeS004G017082E0LogY
  have hBridge38 : (q11EdgeS004G017082E0LogY ^ 2) = N3.frac (70534917502703485100361) (6074289447942269608436041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6074289447942269608436041 - (70534917502703485100361 : Int) * 1) * (6074289447942269608436041 : Int) = (6003754530439566123335680 : Int) * 1 * 6074289447942269608436041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2)) = N3.frac (6003754530439566123335680) (6074289447942269608436041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (123799998120045961029889505454838868405308256039694142408890247030593832203618509004613932901444711221112829158563604743877216125741584076729872820579108288518861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6074289447942269608436041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (122362427070943185388276806010768811580963623081305615731837373985251323426429223708439771514364361555050459841212738837740079350545520307968691059251460995809280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6003754530439566123335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309 : Int) * 6074289447942269608436041 * (122362427070943185388276806010768811580963623081305615731837373985251323426429223708439771514364361555050459841212738837740079350545520307968691059251460995809280 : Int) = (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309 : Int) * 123799998120045961029889505454838868405308256039694142408890247030593832203618509004613932901444711221112829158563604743877216125741584076729872820579108288518861 * (6003754530439566123335680 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))) = N3.frac (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309) (122362427070943185388276806010768811580963623081305615731837373985251323426429223708439771514364361555050459841212738837740079350545520307968691059251460995809280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (122362427070943185388276806010768811580963623081305615731837373985251323426429223708439771514364361555050459841212738837740079350545520307968691059251460995809280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309 : Int) * (61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640 : Int) = (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309 : Int) * 1 * 122362427070943185388276806010768811580963623081305615731837373985251323426429223708439771514364361555050459841212738837740079350545520307968691059251460995809280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2)))) = N3.frac (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309) (61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G017082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G017082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G017082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((682547867023 : Int) * 1099511627776 - (1365095734045 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G017082E0LogUp - q11EdgeS004G017082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1365095734045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1365095734045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1365095734045 : Int) = (1 : Int) * 1099511627776 * (1365095734045 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G017082E0LogUp - q11EdgeS004G017082E0LogDown) / q11EdgeS004G017082E0LogDown) = N3.frac (1) (1365095734045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1697695335481068173291336896120963407151977902143568529916767073547922761486194395333186544890156188639864570748398652197733130929090399096 : Int) * 61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640 - (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309 : Int) * 7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085) * (942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456 : Int) = (203850921233507970671696127678655115732914493922466711503643666726357418152265194732710526903216399603863302650919189930332062231134527602398923806717634045675947 : Int) * 7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 * 61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) = N3.frac (203850921233507970671696127678655115732914493922466711503643666726357418152265194732710526903216399603863302650919189930332062231134527602398923806717634045675947) (942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G017082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((203850921233507970671696127678655115732914493922466711503643666726357418152265194732710526903216399603863302650919189930332062231134527602398923806717634045675947 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456) * (449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 : Int) = (720026283133616155983816704744546751087523148358876370142735378785828191140903207953633684017022735451284510803645605765738042465817466785523107481365169436830504839938767977127 : Int) * 942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) + ((q11EdgeS004G017082E0LogK : Rat) * L2.lo)) = N3.frac (720026283133616155983816704744546751087523148358876370142735378785828191140903207953633684017022735451284510803645605765738042465817466785523107481365169436830504839938767977127) (449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4710953442231312637448657031414599245867099488630266205675738898432175951917525112774931203303027919869442703886690445252993054996002531856794605781181248338657280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1697695335481068173291336896120963407151977902143568529916767073547922761486194395333186544890156188639864570748398652197733130929090399096 : Int) * 61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640 + (32705971784886185657490610821270942243585833000967863275570705305929910422350823396269385921469868525784342692200223511283965653322631924086737263309 : Int) * 7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085) * (4710953442231312637448657031414599245867099488630266205675738898432175951917525112774931203303027919869442703886690445252993054996002531856794605781181248338657280 : Int) = (1019254606172576573013353110984529132731048194717845775800367384576224979378439179868594661319107483451222873007566738426259145576410368722606304349897527766929321 : Int) * 7846678971211035191682251166765397913801749719957443025245468968686483443982265240009015035170980779400616868416847516222875399434691578085 * 61181213535471592694138403005384405790481811540652807865918686992625661713214611854219885757182180777525229920606369418870039675272760153984345529625730497904640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) = N3.frac (1019254606172576573013353110984529132731048194717845775800367384576224979378439179868594661319107483451222873007566738426259145576410368722606304349897527766929321) (4710953442231312637448657031414599245867099488630266205675738898432175951917525112774931203303027919869442703886690445252993054996002531856794605781181248338657280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4710953442231312637448657031414599245867099488630266205675738898432175951917525112774931203303027919869442703886690445252993054996002531856794605781181248338657280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1365095734045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1019254606172576573013353110984529132731048194717845775800367384576224979378439179868594661319107483451222873007566738426259145576410368722606304349897527766929321 : Int) * 1365095734045 + (1 : Int) * 4710953442231312637448657031414599245867099488630266205675738898432175951917525112774931203303027919869442703886690445252993054996002531856794605781181248338657280) * (942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456 : Int) = (203850921235205515784132378544555472318700702775002476469765265741975749751506153684447109461078944325623398838892322199060751644615241448332433984157486078096981 : Int) * 4710953442231312637448657031414599245867099488630266205675738898432175951917525112774931203303027919869442703886690445252993054996002531856794605781181248338657280 * 1365095734045 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) + ((q11EdgeS004G017082E0LogUp - q11EdgeS004G017082E0LogDown) / q11EdgeS004G017082E0LogDown)) = N3.frac (203850921235205515784132378544555472318700702775002476469765265741975749751506153684447109461078944325623398838892322199060751644615241448332433984157486078096981) (942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G017082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((203850921235205515784132378544555472318700702775002476469765265741975749751506153684447109461078944325623398838892322199060751644615241448332433984157486078096981 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456) * (449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 : Int) = (720026283134425608572050953975309653176053532262905074149153816176666069407004689635032768555782708389283315215197245054009215225367270530809432649706926755882129062843198604633 : Int) * 942190688446262527489731406282919849173419897726053241135147779686435190383505022554986240660605583973888540777338089050598610999200506371358921156236249667731456 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) + ((q11EdgeS004G017082E0LogUp - q11EdgeS004G017082E0LogDown) / q11EdgeS004G017082E0LogDown)) + ((q11EdgeS004G017082E0LogK : Rat) * L2.hi)) = N3.frac (720026283134425608572050953975309653176053532262905074149153816176666069407004689635032768555782708389283315215197245054009215225367270530809432649706926755882129062843198604633) (449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1762135406105 : Int) * 449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 ≤ (720026283133616155983816704744546751087523148358876370142735378785828191140903207953633684017022735451284510803645605765738042465817466785523107481365169436830504839938767977127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78362371382269081179990578145086482263386987055867757100689999641118121258048017260190029744581890261734213091681080932508289211428980603028767328088561332921114698890505879552 rfl
  have hInt114 : (720026283133616155983816704744546751087523148358876370142735378785828191140903207953633684017022735451284510803645605765738042465817466785523107481365169436830504839938767977127 : Int) * 1099511627776 < ((1762135406105 : Int)+1) * 449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370909158981892661740756895706556054459473300479825049684487126140148658824418595820304965687606899093490654146048034100926869994580171986463516090679486795078885301109494120447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) + ((q11EdgeS004G017082E0LogK : Rat) * L2.lo))) = N3.frac (1762135406105) 1099511627776 := root129_rdn_cert (1762135406105 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1762135406108 : Int)-1) * 449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 < (720026283134425608572050953975309653176053532262905074149153816176666069407004689635032768555782708389283315215197245054009215225367270530809432649706926755882129062843198604633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69821843550881232647889960115553874770456518309310990908833588957957166213667653387412048492978874038277210344454116614752535720519348460727013033365590979242696430481685086207 rfl
  have hInt118 : (720026283134425608572050953975309653176053532262905074149153816176666069407004689635032768555782708389283315215197245054009215225367270530809432649706926755882129062843198604633 : Int) * 1099511627776 ≤ (1762135406108 : Int) * 449271530364161742920747473851642536722860287535692806785177125781266780082466613080494995432188789355224867237729115033435159206009152589492283418768048128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379449686813280510272857513736088661952403769226381815876343536823309613868798959693082946939209915316947656893274998418682623485489804128765270385402457148757303569518314913792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) + ((q11EdgeS004G017082E0LogUp - q11EdgeS004G017082E0LogDown) / q11EdgeS004G017082E0LogDown)) + ((q11EdgeS004G017082E0LogK : Rat) * L2.hi))) = N3.frac (1762135406108) 1099511627776 := root129_rup_cert (1762135406108 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G017082E0LogPositive.lo = N3.frac (1762135406105) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G017082E0LogPositive.hi = N3.frac (440533851527) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1762135406105 : Int) * 1099511627776 = (1762135406105 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) + ((q11EdgeS004G017082E0LogK : Rat) * L2.lo))) = q11EdgeS004G017082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1762135406108 : Int) * 274877906944 = (440533851527 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E0LogY * q11EdgeS004G017082E0LogP6) / ((1 : Rat) - (q11EdgeS004G017082E0LogY ^ 2))))) + ((q11EdgeS004G017082E0LogUp - q11EdgeS004G017082E0LogDown) / q11EdgeS004G017082E0LogDown)) + ((q11EdgeS004G017082E0LogK : Rat) * L2.hi))) = q11EdgeS004G017082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G017082E0LogValue : QI := ⟨((1762135406105 : Rat) / 1099511627776), ((440533851527 : Rat) / 274877906944)⟩
theorem q11EdgeS004G017082E0LogValue_exact : logI q11EdgeS004G017082E0LogArgument = q11EdgeS004G017082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082E0LogArgument q11EdgeS004G017082E0LogK q11EdgeS004G017082E0LogPositive q11EdgeS004G017082E0LogValue q11EdgeS004G017082E0LogK_exact q11EdgeS004G017082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E0LogArgument = N3.frac (625409939519422399092440670732191770458721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (625409939519422399092440670732191770458721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625409939519422399092440670732191770458720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082E0LogPositive.lo = N3.frac (1762135406105) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G017082E0LogPositive.hi = N3.frac (440533851527) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G017082E0LogValue.lo = N3.frac (1762135406105) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G017082E0LogValue.hi = N3.frac (440533851527) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1762135406105 : Int) * 1099511627776 = (1762135406105 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G017082E0LogPositive.lo = q11EdgeS004G017082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (440533851527 : Int) * 274877906944 = (440533851527 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G017082E0LogPositive.hi = q11EdgeS004G017082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082E0AtanMagnitude : Rat := ((745635846085159952561 : Rat) / 263509249462500000000)
def q11EdgeS004G017082E0AtanReduced : Rat := ((263509249462500000000 : Rat) / 745635846085159952561)
def q11EdgeS004G017082E0AtanRatio : Rat := ((308401151764840047439 : Rat) / 3246052633803139810244)
def q11EdgeS004G017082E0AtanDown : Rat := ((52231231381 : Rat) / 549755813888)
def q11EdgeS004G017082E0AtanUp : Rat := ((104462462763 : Rat) / 1099511627776)
def q11EdgeS004G017082E0AtanIndex : Nat := 1
theorem q11EdgeS004G017082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082E0AtanArgument = q11EdgeS004G017082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082E0AtanArgument = N3.frac (745635846085159952561) (263509249462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (0 : Int) * 263509249462500000000 ≤ (745635846085159952561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745635846085159952561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082E0AtanMagnitude = N3.frac (745635846085159952561) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (745635846085159952561 : Int) * 263509249462500000000 = (745635846085159952561 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082E0AtanArgument = q11EdgeS004G017082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082E0AtanMagnitude = q11EdgeS004G017082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G017082E0AtanMagnitude = N3.frac (745635846085159952561) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (1 : Int) * 263509249462500000000 < (745635846085159952561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482126596622659952560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263509249462500000000 * (745635846085159952561 : Int) = (263509249462500000000 : Int) * 1 * (745635846085159952561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082E0AtanMagnitude) = N3.frac (263509249462500000000) (745635846085159952561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082E0AtanReduced = N3.frac (263509249462500000000) (745635846085159952561) := rfl
  have hInt14 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263509249462500000000 : Int) * 745635846085159952561 = (263509249462500000000 : Int) * 745635846085159952561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082E0AtanMagnitude) = q11EdgeS004G017082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082E0AtanIndex_exact : atIdx q11EdgeS004G017082E0AtanReduced = q11EdgeS004G017082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G017082E0AtanReduced = N3.frac (263509249462500000000) (745635846085159952561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (745635846085159952561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745635846085159952560 rfl
  have hInt12 : (1 : Int) * 745635846085159952561 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1362438149614840047439 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (745635846085159952561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745635846085159952560 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (263509249462500000000 : Int) * 8 < (3 : Int) * 745635846085159952561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128833542555479857682 rfl
  have hBridge25 : q11EdgeS004G017082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G017082E0AtanIndex]
theorem q11EdgeS004G017082E0AtanRatio_exact : (q11EdgeS004G017082E0AtanReduced - (q11EdgeS004G017082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082E0AtanReduced * ((q11EdgeS004G017082E0AtanIndex : Rat) / 4)) = q11EdgeS004G017082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G017082E0AtanReduced = N3.frac (263509249462500000000) (745635846085159952561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G017082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G017082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2982543384340639810244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263509249462500000000 : Int) * 4 - (1 : Int) * 745635846085159952561) * (2982543384340639810244 : Int) = (308401151764840047439 : Int) * 745635846085159952561 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082E0AtanReduced - ((q11EdgeS004G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (308401151764840047439) (2982543384340639810244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263509249462500000000 : Int) * (1 : Int) * (745635846085159952561 : Int) = (65877312365625000000 : Int) * 745635846085159952561 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082E0AtanReduced * ((q11EdgeS004G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (65877312365625000000) (745635846085159952561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 745635846085159952561 + (65877312365625000000 : Int) * 1) * (745635846085159952561 : Int) = (811513158450784952561 : Int) * 1 * 745635846085159952561 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082E0AtanReduced * ((q11EdgeS004G017082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (811513158450784952561) (745635846085159952561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2982543384340639810244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (745635846085159952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3246052633803139810244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (811513158450784952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (308401151764840047439 : Int) * 745635846085159952561 * (3246052633803139810244 : Int) = (308401151764840047439 : Int) * 2982543384340639810244 * (811513158450784952561 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082E0AtanReduced - ((q11EdgeS004G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082E0AtanReduced * ((q11EdgeS004G017082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (308401151764840047439) (3246052633803139810244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082E0AtanRatio = N3.frac (308401151764840047439) (3246052633803139810244) := rfl
  have hInt35 : (3246052633803139810244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3246052633803139810244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (308401151764840047439 : Int) * 3246052633803139810244 = (308401151764840047439 : Int) * 3246052633803139810244 := rfl
  have hBridge38 : ((q11EdgeS004G017082E0AtanReduced - ((q11EdgeS004G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082E0AtanReduced * ((q11EdgeS004G017082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082E0AtanDown_exact : rdn q11EdgeS004G017082E0AtanRatio = q11EdgeS004G017082E0AtanDown := by
  have hBridge1 : q11EdgeS004G017082E0AtanRatio = N3.frac (308401151764840047439) (3246052633803139810244) := rfl
  have hInt2 : 0 < (3246052633803139810244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104462462762 : Int) * 3246052633803139810244 ≤ (308401151764840047439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2799980857634353931736 rfl
  have hInt4 : (308401151764840047439 : Int) * 1099511627776 < ((104462462762 : Int)+1) * 3246052633803139810244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446071776168785878507 rfl
  have hBridge5 : (rdn q11EdgeS004G017082E0AtanRatio) = N3.frac (104462462762) 1099511627776 := root129_rdn_cert (104462462762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104462462762 : Int) * 549755813888 = (52231231381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082E0AtanRatio) = q11EdgeS004G017082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082E0AtanUp_exact : rup q11EdgeS004G017082E0AtanRatio = q11EdgeS004G017082E0AtanUp := by
  have hBridge1 : q11EdgeS004G017082E0AtanRatio = N3.frac (308401151764840047439) (3246052633803139810244) := rfl
  have hInt2 : 0 < (3246052633803139810244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104462462763 : Int)-1) * 3246052633803139810244 < (308401151764840047439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2799980857634353931735 rfl
  have hInt4 : (308401151764840047439 : Int) * 1099511627776 ≤ (104462462763 : Int) * 3246052633803139810244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446071776168785878508 rfl
  have hBridge5 : (rup q11EdgeS004G017082E0AtanRatio) = N3.frac (104462462763) 1099511627776 := root129_rup_cert (104462462763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082E0AtanUp = N3.frac (104462462763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104462462763 : Int) * 1099511627776 = (104462462763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082E0AtanRatio) = q11EdgeS004G017082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082E0AtanH0 : Rat := ((1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G017082E0AtanH1 : Rat := ((1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G017082E0AtanH2 : Rat := ((2715592687061545006912934944986116992303250378881745551895670816729163531 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G017082E0AtanH3 : Rat := ((8980022367560857426445705309224786931209573592719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G017082E0AtanH4 : Rat := ((3299993090156050197937535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G017082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082E0AtanP1 : Rat := ((2728101531575559167161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G017082E0AtanP2 : Rat := ((7442537966584911651557286401885063940799921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G017082E0AtanP3 : Rat := ((20303999225449545271724905764747201013079275586991086138894594281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G017082E0AtanP4 : Rat := ((55391371384057871503283855780057717115605429562035069103789010249652928064537353606241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G017082E0AtanP5 : Rat := ((151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G017082E0AtanP6 : Rat := ((412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G017082E0AtanH6_exact : hsum (-q11EdgeS004G017082E0AtanDown ^ 2) 6 0 = q11EdgeS004G017082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge8 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (-2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082E0AtanH5_exact : hsum (-q11EdgeS004G017082E0AtanDown ^ 2) 5 1 = q11EdgeS004G017082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge8 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (-2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2728101531575559167161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH6)) = q11EdgeS004G017082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E0AtanDown ^ 2) 5 0 q11EdgeS004G017082E0AtanH6 q11EdgeS004G017082E0AtanH5 q11EdgeS004G017082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b3071f129d240f89 : q11EdgeS004G017082E0AtanH4 = N3.frac (3299993090156050197937535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanH4_exact : hsum (-q11EdgeS004G017082E0AtanDown ^ 2) 4 2 = q11EdgeS004G017082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge8 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (-2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E0AtanH4 = N3.frac (3299993090156050197937535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b3071f129d240f89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2728101531575559167161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2728101531575559167161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH5) = N3.frac (-2728101531575559167161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2728101531575559167161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299993090156050197937535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH5)) = N3.frac (3299993090156050197937535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299993090156050197937535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299993090156050197937535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH5)) = q11EdgeS004G017082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E0AtanDown ^ 2) 4 1 q11EdgeS004G017082E0AtanH5 q11EdgeS004G017082E0AtanH4 q11EdgeS004G017082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_067ce8af847c633f : q11EdgeS004G017082E0AtanH3 = N3.frac (8980022367560857426445705309224786931209573592719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanH3_exact : hsum (-q11EdgeS004G017082E0AtanDown ^ 2) 3 3 = q11EdgeS004G017082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge8 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (-2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E0AtanH3 = N3.frac (8980022367560857426445705309224786931209573592719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_067ce8af847c633f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E0AtanH4 = N3.frac (3299993090156050197937535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b3071f129d240f89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2728101531575559167161 : Int) * (3299993090156050197937535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9002716203443482848513513315316321844501288135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH4) = N3.frac (-9002716203443482848513513315316321844501288135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9002716203443482848513513315316321844501288135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8980022367560857426445705309224786931209573592719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH4)) = N3.frac (8980022367560857426445705309224786931209573592719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8980022367560857426445705309224786931209573592719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8980022367560857426445705309224786931209573592719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH4)) = q11EdgeS004G017082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E0AtanDown ^ 2) 3 2 q11EdgeS004G017082E0AtanH4 q11EdgeS004G017082E0AtanH3 q11EdgeS004G017082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e829c9f856f8a669 : q11EdgeS004G017082E0AtanH2 = N3.frac (2715592687061545006912934944986116992303250378881745551895670816729163531) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanH2_exact : hsum (-q11EdgeS004G017082E0AtanDown ^ 2) 2 4 = q11EdgeS004G017082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge8 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (-2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E0AtanH2 = N3.frac (2715592687061545006912934944986116992303250378881745551895670816729163531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e829c9f856f8a669
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E0AtanH3 = N3.frac (8980022367560857426445705309224786931209573592719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_067ce8af847c633f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2728101531575559167161 : Int) * (8980022367560857426445705309224786931209573592719 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3499773253503650582245675295117017373477754819545504789737755179071537 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH3) = N3.frac (-3499773253503650582245675295117017373477754819545504789737755179071537) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3499773253503650582245675295117017373477754819545504789737755179071537 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2715592687061545006912934944986116992303250378881745551895670816729163531 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH3)) = N3.frac (2715592687061545006912934944986116992303250378881745551895670816729163531) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2715592687061545006912934944986116992303250378881745551895670816729163531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2715592687061545006912934944986116992303250378881745551895670816729163531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH3)) = q11EdgeS004G017082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E0AtanDown ^ 2) 2 3 q11EdgeS004G017082E0AtanH3 q11EdgeS004G017082E0AtanH2 q11EdgeS004G017082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a8d2c14d33d5aeeb : q11EdgeS004G017082E0AtanH1 = N3.frac (1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanH1_exact : hsum (-q11EdgeS004G017082E0AtanDown ^ 2) 1 5 = q11EdgeS004G017082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge8 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (-2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E0AtanH1 = N3.frac (1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a8d2c14d33d5aeeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E0AtanH2 = N3.frac (2715592687061545006912934944986116992303250378881745551895670816729163531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e829c9f856f8a669
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2728101531575559167161 : Int) * (2715592687061545006912934944986116992303250378881745551895670816729163531 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-7408412568707989089898228351648753365021995423700989143301454679745840041308515989002534005491 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH2) = N3.frac (-7408412568707989089898228351648753365021995423700989143301454679745840041308515989002534005491) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-7408412568707989089898228351648753365021995423700989143301454679745840041308515989002534005491 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH2)) = N3.frac (1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH2)) = q11EdgeS004G017082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E0AtanDown ^ 2) 1 4 q11EdgeS004G017082E0AtanH2 q11EdgeS004G017082E0AtanH1 q11EdgeS004G017082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ecc4d6b81cd1a919 : q11EdgeS004G017082E0AtanH0 = N3.frac (1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanH0_exact : hsum (-q11EdgeS004G017082E0AtanDown ^ 2) 0 6 = q11EdgeS004G017082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge8 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (-2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E0AtanH0 = N3.frac (1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ecc4d6b81cd1a919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E0AtanH1 = N3.frac (1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a8d2c14d33d5aeeb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2728101531575559167161 : Int) * (1369301981677191087453768105702945383000002403751485366486627706611919217590744963517984748590349 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-3735594833402993261628210645131917817581299789782258923000468116986717943818657144316293250807947829268080239202329189 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH1) = N3.frac (-3735594833402993261628210645131917817581299789782258923000468116986717943818657144316293250807947829268080239202329189) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-3735594833402993261628210645131917817581299789782258923000468116986717943818657144316293250807947829268080239202329189 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH1)) = N3.frac (1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082E0AtanDown ^ 2)) * q11EdgeS004G017082E0AtanH1)) = q11EdgeS004G017082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E0AtanDown ^ 2) 0 5 q11EdgeS004G017082E0AtanH1 q11EdgeS004G017082E0AtanH0 q11EdgeS004G017082E0AtanH1_exact hBridge33
theorem q11EdgeS004G017082E0AtanP0_exact : (q11EdgeS004G017082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d336e49f00b85aa : q11EdgeS004G017082E0AtanP1 = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanP1_exact : (q11EdgeS004G017082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G017082E0AtanP1 = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d336e49f00b85aa
  have hBridge2 : q11EdgeS004G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge10 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2728101531575559167161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E0AtanP0 * (q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2728101531575559167161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2728101531575559167161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E0AtanP0 * (q11EdgeS004G017082E0AtanDown ^ 2)) = q11EdgeS004G017082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0AtanDown ^ 2) 0 q11EdgeS004G017082E0AtanP0 q11EdgeS004G017082E0AtanP1 q11EdgeS004G017082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d8099b8929154511 : q11EdgeS004G017082E0AtanP2 = N3.frac (7442537966584911651557286401885063940799921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanP2_exact : (q11EdgeS004G017082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G017082E0AtanP2 = N3.frac (7442537966584911651557286401885063940799921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d8099b8929154511
  have hBridge2 : q11EdgeS004G017082E0AtanP1 = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d336e49f00b85aa
  have hBridge3 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge10 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2728101531575559167161 : Int) * (2728101531575559167161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7442537966584911651557286401885063940799921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E0AtanP1 * (q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (7442537966584911651557286401885063940799921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7442537966584911651557286401885063940799921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7442537966584911651557286401885063940799921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E0AtanP1 * (q11EdgeS004G017082E0AtanDown ^ 2)) = q11EdgeS004G017082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0AtanDown ^ 2) 1 q11EdgeS004G017082E0AtanP1 q11EdgeS004G017082E0AtanP2 q11EdgeS004G017082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36131eeb5c13623c : q11EdgeS004G017082E0AtanP3 = N3.frac (20303999225449545271724905764747201013079275586991086138894594281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanP3_exact : (q11EdgeS004G017082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G017082E0AtanP3 = N3.frac (20303999225449545271724905764747201013079275586991086138894594281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_36131eeb5c13623c
  have hBridge2 : q11EdgeS004G017082E0AtanP2 = N3.frac (7442537966584911651557286401885063940799921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d8099b8929154511
  have hBridge3 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge10 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7442537966584911651557286401885063940799921 : Int) * (2728101531575559167161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (20303999225449545271724905764747201013079275586991086138894594281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E0AtanP2 * (q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (20303999225449545271724905764747201013079275586991086138894594281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20303999225449545271724905764747201013079275586991086138894594281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (20303999225449545271724905764747201013079275586991086138894594281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E0AtanP2 * (q11EdgeS004G017082E0AtanDown ^ 2)) = q11EdgeS004G017082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0AtanDown ^ 2) 2 q11EdgeS004G017082E0AtanP2 q11EdgeS004G017082E0AtanP3 q11EdgeS004G017082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5b25791b28c3595 : q11EdgeS004G017082E0AtanP4 = N3.frac (55391371384057871503283855780057717115605429562035069103789010249652928064537353606241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanP4_exact : (q11EdgeS004G017082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G017082E0AtanP4 = N3.frac (55391371384057871503283855780057717115605429562035069103789010249652928064537353606241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5b25791b28c3595
  have hBridge2 : q11EdgeS004G017082E0AtanP3 = N3.frac (20303999225449545271724905764747201013079275586991086138894594281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_36131eeb5c13623c
  have hBridge3 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge10 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20303999225449545271724905764747201013079275586991086138894594281 : Int) * (2728101531575559167161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (55391371384057871503283855780057717115605429562035069103789010249652928064537353606241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E0AtanP3 * (q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (55391371384057871503283855780057717115605429562035069103789010249652928064537353606241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55391371384057871503283855780057717115605429562035069103789010249652928064537353606241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (55391371384057871503283855780057717115605429562035069103789010249652928064537353606241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E0AtanP3 * (q11EdgeS004G017082E0AtanDown ^ 2)) = q11EdgeS004G017082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0AtanDown ^ 2) 3 q11EdgeS004G017082E0AtanP3 q11EdgeS004G017082E0AtanP4 q11EdgeS004G017082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e4faa7763e3d5ac3 : q11EdgeS004G017082E0AtanP5 = N3.frac (151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanP5_exact : (q11EdgeS004G017082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G017082E0AtanP5 = N3.frac (151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4faa7763e3d5ac3
  have hBridge2 : q11EdgeS004G017082E0AtanP4 = N3.frac (55391371384057871503283855780057717115605429562035069103789010249652928064537353606241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5b25791b28c3595
  have hBridge3 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge10 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55391371384057871503283855780057717115605429562035069103789010249652928064537353606241 : Int) * (2728101531575559167161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E0AtanP4 * (q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E0AtanP4 * (q11EdgeS004G017082E0AtanDown ^ 2)) = q11EdgeS004G017082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0AtanDown ^ 2) 4 q11EdgeS004G017082E0AtanP4 q11EdgeS004G017082E0AtanP5 q11EdgeS004G017082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0552bd0905b60a30 : q11EdgeS004G017082E0AtanP6 = N3.frac (412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanP6_exact : (q11EdgeS004G017082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G017082E0AtanP6 = N3.frac (412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0552bd0905b60a30
  have hBridge2 : q11EdgeS004G017082E0AtanP5 = N3.frac (151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4faa7763e3d5ac3
  have hBridge3 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52231231381 : Int) * (52231231381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2728101531575559167161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E0AtanDown ^ 2) = (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanDown) := pow_two q11EdgeS004G017082E0AtanDown
  have hBridge10 : (q11EdgeS004G017082E0AtanDown ^ 2) = N3.frac (2728101531575559167161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151113285108918879822423954876215068440794932035669327692752150120704730680251953146004606155354029891851801 : Int) * (2728101531575559167161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E0AtanP5 * (q11EdgeS004G017082E0AtanDown ^ 2)) = N3.frac (412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E0AtanP5 * (q11EdgeS004G017082E0AtanDown ^ 2)) = q11EdgeS004G017082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E0AtanDown ^ 2) 5 q11EdgeS004G017082E0AtanP5 q11EdgeS004G017082E0AtanP6 q11EdgeS004G017082E0AtanP5_exact hBridge19
def q11EdgeS004G017082E0AtanSeries : QI := ⟨((255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717 : Rat) / (6435 * 2 ^ 507)), ((255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G017082E0AtanShifted : QI := ⟨((87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221 : Rat) / (613689422607421875 * 2 ^ 507)), ((87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G017082E0AtanPositive : QI := ⟨((316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133 : Rat) / (613689422607421875 * 2 ^ 507)), ((316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G017082E0AtanValue : QI := ⟨((1353602094577 : Rat) / 1099511627776), ((1353602094579 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0a36d305049ec658 : q11EdgeS004G017082E0AtanSeries.lo = N3.frac (255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e36f1a05130193e : q11EdgeS004G017082E0AtanSeries.hi = N3.frac (255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanSeries_exact : atser q11EdgeS004G017082E0AtanRatio = q11EdgeS004G017082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082E0AtanRatio q11EdgeS004G017082E0AtanDown q11EdgeS004G017082E0AtanUp q11EdgeS004G017082E0AtanH0 q11EdgeS004G017082E0AtanP6 q11EdgeS004G017082E0AtanSeries
    q11EdgeS004G017082E0AtanDown_exact q11EdgeS004G017082E0AtanUp_exact q11EdgeS004G017082E0AtanH0_exact q11EdgeS004G017082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E0AtanDown = N3.frac (52231231381) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082E0AtanUp = N3.frac (104462462763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082E0AtanH0 = N3.frac (1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ecc4d6b81cd1a919
  have hBridge7 : q11EdgeS004G017082E0AtanP6 = N3.frac (412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0552bd0905b60a30
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (52231231381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52231231381 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G017082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (52231231381 : Int) * (1244519961468374108183371779727417767527344840298563091517601466929517747777212975025287661703946179671485894493717601691 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (65002810065727852558395217003688522525371216598210741954882520653340661102897609337861174184543265631192378323379117904795017865271 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanH0) = N3.frac (65002810065727852558395217003688522525371216598210741954882520653340661102897609337861174184543265631192378323379117904795017865271) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52231231381 : Int) * (412252384547055734322611893072580622739412626583252985407577274939869631787202885256074051727831357748426042358866652483597906961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (21532449684646256941707205087336389533079330967102838140482185238021783599852666454600797231466522483905427807012071162795720585847301543141 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanP6) = N3.frac (21532449684646256941707205087336389533079330967102838140482185238021783599852666454600797231466522483905427807012071162795720585847301543141) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21532449684646256941707205087336389533079330967102838140482185238021783599852666454600797231466522483905427807012071162795720585847301543141 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (21532449684646256941707205087336389533079330967102838140482185238021783599852666454600797231466522483905427807012071162795720585847301543141 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanP6) / (13 : Rat)) = N3.frac (21532449684646256941707205087336389533079330967102838140482185238021783599852666454600797231466522483905427807012071162795720585847301543141) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((65002810065727852558395217003688522525371216598210741954882520653340661102897609337861174184543265631192378323379117904795017865271 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (21532449684646256941707205087336389533079330967102838140482185238021783599852666454600797231466522483905427807012071162795720585847301543141 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanH0) - ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanP6) / (13 : Rat))) = N3.frac (255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((65002810065727852558395217003688522525371216598210741954882520653340661102897609337861174184543265631192378323379117904795017865271 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (21532449684646256941707205087336389533079330967102838140482185238021783599852666454600797231466522483905427807012071162795720585847301543141 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (255396620166894020903630760198394413442509037030628064212173938965031066566142558401447986444222955572372480394959362950250577739956673125519919208847599307 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanH0) + ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanP6) / (13 : Rat))) = N3.frac (255396620166894020903630760198394413442509037030628064212173938965031066566142558401447986444222955572372480394959362950250577739956673125519919208847599307) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((104462462763 : Int) * 549755813888 - (52231231381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G017082E0AtanUp - q11EdgeS004G017082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((255396620166894020903630760198394413442509037030628064212173938965031066566142558401447986444222955572372480394959362950250577739956673125519919208847599307 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanH0) + ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G017082E0AtanUp - q11EdgeS004G017082E0AtanDown)) = N3.frac (255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G017082E0AtanSeries.lo = N3.frac (255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a36d305049ec658
  have hBridge52 : q11EdgeS004G017082E0AtanSeries.hi = N3.frac (255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e36f1a05130193e
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanH0) - ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanP6) / (13 : Rat))) = q11EdgeS004G017082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanH0) + ((q11EdgeS004G017082E0AtanDown * q11EdgeS004G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G017082E0AtanUp - q11EdgeS004G017082E0AtanDown)) = q11EdgeS004G017082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4b7b139f97d8c2bc : q11EdgeS004G017082E0AtanShifted.lo = N3.frac (87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_882d64e18825d092 : q11EdgeS004G017082E0AtanShifted.hi = N3.frac (87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanShifted_exact : atanS q11EdgeS004G017082E0AtanReduced = q11EdgeS004G017082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082E0AtanReduced q11EdgeS004G017082E0AtanRatio q11EdgeS004G017082E0AtanIndex q11EdgeS004G017082E0AtanSeries q11EdgeS004G017082E0AtanShifted
    q11EdgeS004G017082E0AtanIndex_exact q11EdgeS004G017082E0AtanRatio_exact q11EdgeS004G017082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082E0AtanSeries.lo = N3.frac (255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a36d305049ec658
  have hBridge9 : q11EdgeS004G017082E0AtanSeries.hi = N3.frac (255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e36f1a05130193e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (255396620166872703778442960404022123309472574004990315674516507155271989202756916835684132304432900783113328537700296576721635789505505362139930380319889717 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G017082E0AtanSeries.lo) = N3.frac (87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (255396620169346224507303051459251417614105597721239908578390868818031393108524060737788952235906814187266715115957102977321653376960116451142016390969910987 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G017082E0AtanSeries.hi) = N3.frac (87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082E0AtanShifted.lo = N3.frac (87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b7b139f97d8c2bc
  have hBridge21 : q11EdgeS004G017082E0AtanShifted.hi = N3.frac (87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_882d64e18825d092
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G017082E0AtanSeries.lo) = q11EdgeS004G017082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G017082E0AtanSeries.hi) = q11EdgeS004G017082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4a7887c7135793e2 : q11EdgeS004G017082E0AtanPositive.lo = N3.frac (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_549573056ed33a0a : q11EdgeS004G017082E0AtanPositive.hi = N3.frac (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E0AtanPositive_exact : atanP q11EdgeS004G017082E0AtanMagnitude = q11EdgeS004G017082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082E0AtanMagnitude q11EdgeS004G017082E0AtanReduced q11EdgeS004G017082E0AtanShifted q11EdgeS004G017082E0AtanPositive
    q11EdgeS004G017082E0AtanReduced_exact q11EdgeS004G017082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E0AtanMagnitude = N3.frac (745635846085159952561) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (1 : Int) * 263509249462500000000 < (745635846085159952561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482126596622659952560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082E0AtanShifted.lo = N3.frac (87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b7b139f97d8c2bc
  have hBridge24 : q11EdgeS004G017082E0AtanShifted.hi = N3.frac (87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_882d64e18825d092
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (87348418543589776445339161693742843866602243372416941532090910073859906399910618707379698834834175096725332184148084489528469996589309345273402853750363988999319161036507 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082E0AtanShifted.hi) = N3.frac (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (87348418543353883125803663665268695824341315037683407039286385737643084050613062901195724864199798754058144455499821714782137611009342948218746810660168234843174896509221 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082E0AtanShifted.lo) = N3.frac (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082E0AtanPositive.lo = N3.frac (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a7887c7135793e2
  have hBridge46 : q11EdgeS004G017082E0AtanPositive.hi = N3.frac (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_549573056ed33a0a
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082E0AtanShifted.hi) = q11EdgeS004G017082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082E0AtanShifted.lo) = q11EdgeS004G017082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082E0AtanValue_exact : atanI q11EdgeS004G017082E0AtanArgument = q11EdgeS004G017082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082E0AtanArgument q11EdgeS004G017082E0AtanMagnitude q11EdgeS004G017082E0AtanPositive q11EdgeS004G017082E0AtanValue
    q11EdgeS004G017082E0AtanMagnitude_exact q11EdgeS004G017082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E0AtanArgument = N3.frac (745635846085159952561) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (0 : Int) * 263509249462500000000 ≤ (745635846085159952561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745635846085159952561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082E0AtanPositive.lo = N3.frac (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a7887c7135793e2
  have hBridge10 : q11EdgeS004G017082E0AtanPositive.hi = N3.frac (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_549573056ed33a0a
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1353602094577 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 231366676583110905091840056837652671065079956492431994956525411947588789936951875433590269548171292909824212428452650432902301191816548462510863805080307423147272551006208 rfl
  have hInt13 : (316553872514942884861388109300003641501168278633929433989110651147412016629258983214505868054463525647671236349575637162435627650239166090815878884157960232252859266212133 : Int) * 1099511627776 < ((1353602094577 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25765508009316743022599343785950851206820575322596348797441628502833829446154579164479103548962413770668412234155370281749957668935069021597645411687692576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS004G017082E0AtanPositive.lo) = N3.frac (1353602094577) 1099511627776 := root129_rdn_cert (1353602094577 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1353602094579 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 233601941148241928653945120204239113987769425374870880499232072350046120704873660537383386572700208384561901342695832914957903659015888725200336720903648891136250147241983 rfl
  have hInt17 : (316553872515178778182209268251439927784001403971780986093274678142703980697326374222941955122013434263328770943709568470584423159132172591443796221551914073829546076823259 : Int) * 1099511627776 ≤ (1353602094579 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23530243444185719460494280419364408284131106440157463254734968100376498678232794060685986524433498295930723319912187799694355201735728758908172495864351108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS004G017082E0AtanPositive.hi) = N3.frac (1353602094579) 1099511627776 := root129_rup_cert (1353602094579 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082E0AtanValue.lo = N3.frac (1353602094577) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082E0AtanValue.hi = N3.frac (1353602094579) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1353602094577 : Int) * 1099511627776 = (1353602094577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082E0AtanPositive.lo) = q11EdgeS004G017082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1353602094579 : Int) * 1099511627776 = (1353602094579 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082E0AtanPositive.hi) = q11EdgeS004G017082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082E0 : EV := ⟨⟨((546133505795 : Rat) / 1099511627776), ((68266688225 : Rat) / 137438953472)⟩, ⟨((1762135406105 : Rat) / 2199023255552), ((440533851527 : Rat) / 549755813888)⟩, ⟨((1353602094577 : Rat) / 1099511627776), ((1353602094579 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082E0AtU_exact : edge q11EdgeS004G017082E0U q11EdgeS004G017082Y = q11EdgeS004G017082E0 := by
  refine q11Edge082_exact q11EdgeS004G017082E0U q11EdgeS004G017082Y q11EdgeS004G017082E0LogArgument q11EdgeS004G017082E0AtanArgument q11EdgeS004G017082E0LogValue q11EdgeS004G017082E0AtanValue q11EdgeS004G017082E0
    q11EdgeS004G017082E0LogArgument_exact q11EdgeS004G017082E0AtanArgument_exact q11EdgeS004G017082E0LogValue_exact q11EdgeS004G017082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E0U = N3.frac (745635846085159952561) (354871197835153445000) := rfl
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
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (745635846085159952561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745635846085159952561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082E0LogValue.lo = N3.frac (1762135406105) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G017082E0LogValue.hi = N3.frac (440533851527) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1762135406105 : Int) * (2199023255552 : Int) = (1762135406105 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.lo) = N3.frac (1762135406105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (440533851527 : Int) * (549755813888 : Int) = (440533851527 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.hi) = N3.frac (440533851527) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082E0AtanValue.lo = N3.frac (1353602094577) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082E0AtanValue.hi = N3.frac (1353602094579) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1762135406105 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-436887849447 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.lo) - (1 : Rat)) = N3.frac (-436887849447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (745635846085159952561 : Int) * (-436887849447 : Int) * (780370016765096983253368176640000 : Int) = (-325759241266739825695383830083767 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.lo) - (1 : Rat))) = N3.frac (-325759241266739825695383830083767) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1353602094577 : Int) * (2438656302390928072666775552 : Int) = (2229291700080332571342890625 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082E0AtanValue.lo) = N3.frac (2229291700080332571342890625) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-325759241266739825695383830083767 : Int) * 2438656302390928072666775552 + (2229291700080332571342890625 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (387614102758966597134341169916233 : Int) * 780370016765096983253368176640000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E0AtanValue.lo)) = N3.frac (387614102758966597134341169916233) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((440533851527 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-109221962361 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.hi) - (1 : Rat)) = N3.frac (-109221962361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (745635846085159952561 : Int) * (-109221962361 : Int) * (195092504191274245813342044160000 : Int) = (-81439810316125729539282087556521 : Int) * 354871197835153445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.hi) - (1 : Rat))) = N3.frac (-81439810316125729539282087556521) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1353602094579 : Int) * (2438656302390928072666775552 : Int) = (2229291700083626436961171875 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082E0AtanValue.hi) = N3.frac (2229291700083626436961171875) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81439810316125729539282087556521 : Int) * 2438656302390928072666775552 + (2229291700083626436961171875 : Int) * 195092504191274245813342044160000) * (195092504191274245813342044160000 : Int) = (96903525690564385417611662443479 : Int) * 195092504191274245813342044160000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E0AtanValue.hi)) = N3.frac (96903525690564385417611662443479) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (546133505795 : Int) * 780370016765096983253368176640000 ≤ (387614102758966597134341169916233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219755337450709633639523767287808 rfl
  have hInt80 : (387614102758966597134341169916233 : Int) * 1099511627776 < ((546133505795 : Int)+1) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560614679314387349613844409352191 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E0AtanValue.lo))) = N3.frac (546133505795) 1099511627776 := root129_rdn_cert (546133505795 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (195092504191274245813342044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((546133505800 : Int)-1) * 195092504191274245813342044160000 < (96903525690564385417611662443479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179176763551047765645166802632703 rfl
  have hInt84 : (96903525690564385417611662443479 : Int) * 1099511627776 ≤ (546133505800 : Int) * 195092504191274245813342044160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15915740640226480168175241527296 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E0AtanValue.hi))) = N3.frac (546133505800) 1099511627776 := root129_rup_cert (546133505800 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082E0.g.lo = N3.frac (546133505795) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (546133505795 : Int) * 1099511627776 = (546133505795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E0AtanValue.lo))) = q11EdgeS004G017082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082E0.g.hi = N3.frac (68266688225) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (546133505800 : Int) * 137438953472 = (68266688225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E0AtanValue.hi))) = q11EdgeS004G017082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082E0.l.lo = N3.frac (1762135406105) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1762135406105 : Int) * 2199023255552 = (1762135406105 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.lo) = q11EdgeS004G017082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082E0.l.hi = N3.frac (440533851527) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (440533851527 : Int) * 549755813888 = (440533851527 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E0LogValue.hi) = q11EdgeS004G017082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082E0.a.lo = N3.frac (1353602094577) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1353602094577 : Int) * 1099511627776 = (1353602094577 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082E0AtanValue.lo = q11EdgeS004G017082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082E0.a.hi = N3.frac (1353602094579) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1353602094579 : Int) * 1099511627776 = (1353602094579 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082E0AtanValue.hi = q11EdgeS004G017082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082E0_exact : edge (q11EdgeS004G017082X) q11EdgeS004G017082Y = q11EdgeS004G017082E0 := by
  rw [q11EdgeS004G017082E0U_exact]
  exact q11EdgeS004G017082E0AtU_exact

end Li2Lean.P0.Q11Data
end
