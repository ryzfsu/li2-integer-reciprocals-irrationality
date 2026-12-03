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
def q11EdgeS004G017082P00U : Rat := ((656918046626371591311 : Rat) / 354871197835153445000)
def q11EdgeS004G017082P00LogArgument : Rat := ((500978444535697776599113017013474410698721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082P00AtanArgument : Rat := ((218972682208790530437 : Rat) / 87836416487500000000)
theorem q11EdgeS004G017082P00U_exact : q11EdgeS004G017082X - pinnedEdge 0 = q11EdgeS004G017082P00U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (8 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (656918046626371591311 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 0) = N3.frac (656918046626371591311) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P00U = N3.frac (656918046626371591311) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (656918046626371591311 : Int) * 354871197835153445000 = (656918046626371591311 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 0) = q11EdgeS004G017082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P00LogArgument_exact : q11EdgeS004G017082P00U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P00LogArgument := by
  have hBridge1 : q11EdgeS004G017082P00U = N3.frac (656918046626371591311) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (656918046626371591311 : Int) * (656918046626371591311 : Int) * (125933567052956615109128606695368025000000 : Int) = (431541319983407720060206767013474410698721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082P00U * q11EdgeS004G017082P00U) = N3.frac (431541319983407720060206767013474410698721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00U ^ 2) = (q11EdgeS004G017082P00U * q11EdgeS004G017082P00U) := pow_two q11EdgeS004G017082P00U
  have hBridge8 : (q11EdgeS004G017082P00U ^ 2) = N3.frac (431541319983407720060206767013474410698721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((431541319983407720060206767013474410698721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (500978444535697776599113017013474410698721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P00U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (500978444535697776599113017013474410698721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P00LogArgument = N3.frac (500978444535697776599113017013474410698721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (500978444535697776599113017013474410698721 : Int) * 125933567052956615109128606695368025000000 = (500978444535697776599113017013474410698721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082P00U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P00AtanArgument_exact : q11EdgeS004G017082P00U / q11EdgeS004G017082Y = q11EdgeS004G017082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P00U = N3.frac (656918046626371591311) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (656918046626371591311 : Int) * 70974239567030689 * (87836416487500000000 : Int) = (218972682208790530437 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P00U / q11EdgeS004G017082Y) = N3.frac (218972682208790530437) (87836416487500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P00AtanArgument = N3.frac (218972682208790530437) (87836416487500000000) := rfl
  have hInt10 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (218972682208790530437 : Int) * 87836416487500000000 = (218972682208790530437 : Int) * 87836416487500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082P00U / q11EdgeS004G017082Y) = q11EdgeS004G017082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P00LogK : Int := 2
def q11EdgeS004G017082P00LogDown : Rat := ((1093496432131 : Rat) / 1099511627776)
def q11EdgeS004G017082P00LogUp : Rat := ((273374108033 : Rat) / 274877906944)
def q11EdgeS004G017082P00LogY : Rat := ((-6015195645 : Rat) / 2193008059907)
theorem q11EdgeS004G017082P00LogK_exact : logRed q11EdgeS004G017082P00LogArgument = q11EdgeS004G017082P00LogK := by
  have hBridge1 : q11EdgeS004G017082P00LogArgument = N3.frac (500978444535697776599113017013474410698721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (58481129927869593535781201074847871451681 : Int) * 500978444535697776599113017013474410698721 + (-232644768123133310733447815172917735935832 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P00LogArgument.num = (500978444535697776599113017013474410698721 : Int) ∧ q11EdgeS004G017082P00LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (58481129927869593535781201074847871451681) (-232644768123133310733447815172917735935832) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 500978444535697776599113017013474410698721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (500978444535697776599113017013474410698721 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 500978444535697776599113017013474410698721 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (500978444535697776599113017013474410698721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (500978444535697776599113017013474410698721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P00LogArgument / pow2z (2 : Int)) = N3.frac (500978444535697776599113017013474410698721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (500978444535697776599113017013474410698721 : Int) * 3 ≤ (4 : Int) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512001739240212511948718656085465167903837 rfl
  have hBridge42 : (q11EdgeS004G017082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (503734268211826460436514426781472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503734268211826460436514426781472099999999 rfl
  have hInt45 : (2 : Int) * 503734268211826460436514426781472100000000 ≤ (500978444535697776599113017013474410698721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495466797183440408924310197477479032096163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 500978444535697776599113017013474410698721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G017082P00LogDown_exact : rdn (q11EdgeS004G017082P00LogArgument / pow2z q11EdgeS004G017082P00LogK) = q11EdgeS004G017082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogArgument = N3.frac (500978444535697776599113017013474410698721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (503734268211826460436514426781472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500978444535697776599113017013474410698721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (500978444535697776599113017013474410698721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P00LogArgument / pow2z q11EdgeS004G017082P00LogK) = N3.frac (500978444535697776599113017013474410698721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (503734268211826460436514426781472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1093496432131 : Int) * 503734268211826460436514426781472100000000 ≤ (500978444535697776599113017013474410698721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381151062207800215027256466753031131274496 rfl
  have hInt18 : (500978444535697776599113017013474410698721 : Int) * 1099511627776 < ((1093496432131 : Int)+1) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122583206004026245409257960028440968725503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P00LogArgument / pow2z q11EdgeS004G017082P00LogK)) = N3.frac (1093496432131) 1099511627776 := root129_rdn_cert (1093496432131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P00LogDown = N3.frac (1093496432131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1093496432131 : Int) * 1099511627776 = (1093496432131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P00LogArgument / pow2z q11EdgeS004G017082P00LogK)) = q11EdgeS004G017082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P00LogUp_exact : rup (q11EdgeS004G017082P00LogArgument / pow2z q11EdgeS004G017082P00LogK) = q11EdgeS004G017082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogArgument = N3.frac (500978444535697776599113017013474410698721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (503734268211826460436514426781472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500978444535697776599113017013474410698721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (500978444535697776599113017013474410698721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P00LogArgument / pow2z q11EdgeS004G017082P00LogK) = N3.frac (500978444535697776599113017013474410698721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (503734268211826460436514426781472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1093496432132 : Int)-1) * 503734268211826460436514426781472100000000 < (500978444535697776599113017013474410698721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381151062207800215027256466753031131274495 rfl
  have hInt18 : (500978444535697776599113017013474410698721 : Int) * 1099511627776 ≤ (1093496432132 : Int) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122583206004026245409257960028440968725504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P00LogArgument / pow2z q11EdgeS004G017082P00LogK)) = N3.frac (1093496432132) 1099511627776 := root129_rup_cert (1093496432132 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P00LogUp = N3.frac (273374108033) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1093496432132 : Int) * 274877906944 = (273374108033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P00LogArgument / pow2z q11EdgeS004G017082P00LogK)) = q11EdgeS004G017082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P00LogY_exact : logCoordinate q11EdgeS004G017082P00LogDown = q11EdgeS004G017082P00LogY := by
  have hBridge1 : q11EdgeS004G017082P00LogDown = N3.frac (1093496432131) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1093496432131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-6015195645 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P00LogDown - (1 : Rat)) = N3.frac (-6015195645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1093496432131 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2193008059907 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P00LogDown + (1 : Rat)) = N3.frac (2193008059907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6015195645 : Int) * 1099511627776 * (2193008059907 : Int) = (-6015195645 : Int) * 1099511627776 * (2193008059907 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P00LogDown - (1 : Rat)) / (q11EdgeS004G017082P00LogDown + (1 : Rat))) = N3.frac (-6015195645) (2193008059907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P00LogDown = ((q11EdgeS004G017082P00LogDown - (1 : Rat)) / (q11EdgeS004G017082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P00LogDown = N3.frac (-6015195645) (2193008059907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt23 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6015195645 : Int) * 2193008059907 = (-6015195645 : Int) * 2193008059907 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P00LogDown = q11EdgeS004G017082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P00LogH0 : Rat := ((28300626687103063138249985646242940047407327867205192979632152470984624994977803347847581205507087343823103964418921322544164 : Rat) / 28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739)
def q11EdgeS004G017082P00LogH1 : Rat := ((5884593507349893962001965333879343930389741165497660260671236182176104557041118624575707754207069771 : Rat) / 17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233)
def q11EdgeS004G017082P00LogH2 : Rat := ((1223591315847468069471989851762553254301952777456349369722182308849541212064 : Rat) / 6117923701825549027554153088441183469136822169950604589522443568137818689695)
def q11EdgeS004G017082P00LogH3 : Rat := ((36346123488328071878430447184997756883564074919073 : Rat) / 254421375637153006556824576989401023898742056377211)
def q11EdgeS004G017082P00LogH4 : Rat := ((52902453502195533752029364 : Rat) / 476119150730889345984016251)
def q11EdgeS004G017082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P00LogP1 : Rat := ((36182578647626966025 : Rat) / 4809284350817064100848649)
def q11EdgeS004G017082P00LogP2 : Rat := ((1309178997591710845626512022746504300625 : Rat) / 23129215967013909686984052453581911263522005125201)
def q11EdgeS004G017082P00LogP3 : Rat := ((47369472044183512019297706773148287679203879138383261265625 : Rat) / 111234976396828164137348237971657881257033130362738265264044428511596703449)
def q11EdgeS004G017082P00LogP4 : Rat := ((1713949647735236832132799417927461313253351821933821878439797898351620375390625 : Rat) / 534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401)
def q11EdgeS004G017082P00LogP5 : Rat := ((62015117927252740309506863376512084231019599891392983555661617228076249182591821888052042978515625 : Rat) / 2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249)
def q11EdgeS004G017082P00LogP6 : Rat := ((2243866881744683272871755095669141248076145049883586826127701258086862552960456543110378168465825717260228476806640625 : Rat) / 12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601)
theorem q11EdgeS004G017082P00LogH6_exact : hsum (q11EdgeS004G017082P00LogY ^ 2) 6 0 = q11EdgeS004G017082P00LogH6 := by
  have hBridge1 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt2 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge6 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge8 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P00LogH5_exact : hsum (q11EdgeS004G017082P00LogY ^ 2) 5 1 = q11EdgeS004G017082P00LogH5 := by
  have hBridge1 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt2 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge6 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge8 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36182578647626966025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4809284350817064100848649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH6)) = q11EdgeS004G017082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 5 0 q11EdgeS004G017082P00LogH6 q11EdgeS004G017082P00LogH5 q11EdgeS004G017082P00LogH6_exact hBridge32
theorem q11EdgeS004G017082P00LogH4_exact : hsum (q11EdgeS004G017082P00LogY ^ 2) 4 2 = q11EdgeS004G017082P00LogH4 := by
  have hBridge1 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt2 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge6 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge8 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogH4 = N3.frac (52902453502195533752029364) (476119150730889345984016251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52902127858987705109335139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36182578647626966025 : Int) * (1 : Int) * (52902127858987705109335139 : Int) = (36182578647626966025 : Int) * 4809284350817064100848649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH5) = N3.frac (36182578647626966025) (52902127858987705109335139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52902127858987705109335139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (476119150730889345984016251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52902127858987705109335139 + (36182578647626966025 : Int) * 9) * (476119150730889345984016251 : Int) = (52902453502195533752029364 : Int) * 9 * 52902127858987705109335139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH5)) = N3.frac (52902453502195533752029364) (476119150730889345984016251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476119150730889345984016251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476119150730889345984016251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52902453502195533752029364 : Int) * 476119150730889345984016251 = (52902453502195533752029364 : Int) * 476119150730889345984016251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH5)) = q11EdgeS004G017082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 4 1 q11EdgeS004G017082P00LogH5 q11EdgeS004G017082P00LogH4 q11EdgeS004G017082P00LogH5_exact hBridge32
theorem q11EdgeS004G017082P00LogH3_exact : hsum (q11EdgeS004G017082P00LogY ^ 2) 3 3 = q11EdgeS004G017082P00LogH3 := by
  have hBridge1 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt2 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge6 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge8 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogH3 = N3.frac (36346123488328071878430447184997756883564074919073) (254421375637153006556824576989401023898742056377211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P00LogH4 = N3.frac (52902453502195533752029364) (476119150730889345984016251) := rfl
  have hInt19 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (476119150730889345984016251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (254421375637153006556824576989401023898742056377211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36182578647626966025 : Int) * (52902453502195533752029364 : Int) * (254421375637153006556824576989401023898742056377211 : Int) = (212683020499513169793329369039183743781150900 : Int) * 4809284350817064100848649 * 476119150730889345984016251 := rfl
  have hBridge23 : ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH4) = N3.frac (212683020499513169793329369039183743781150900) (254421375637153006556824576989401023898742056377211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (254421375637153006556824576989401023898742056377211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (254421375637153006556824576989401023898742056377211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 254421375637153006556824576989401023898742056377211 + (212683020499513169793329369039183743781150900 : Int) * 7) * (254421375637153006556824576989401023898742056377211 : Int) = (36346123488328071878430447184997756883564074919073 : Int) * 7 * 254421375637153006556824576989401023898742056377211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH4)) = N3.frac (36346123488328071878430447184997756883564074919073) (254421375637153006556824576989401023898742056377211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (254421375637153006556824576989401023898742056377211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (254421375637153006556824576989401023898742056377211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36346123488328071878430447184997756883564074919073 : Int) * 254421375637153006556824576989401023898742056377211 = (36346123488328071878430447184997756883564074919073 : Int) * 254421375637153006556824576989401023898742056377211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH4)) = q11EdgeS004G017082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 3 2 q11EdgeS004G017082P00LogH4 q11EdgeS004G017082P00LogH3 q11EdgeS004G017082P00LogH4_exact hBridge32
theorem q11EdgeS004G017082P00LogH2_exact : hsum (q11EdgeS004G017082P00LogY ^ 2) 2 4 = q11EdgeS004G017082P00LogH2 := by
  have hBridge1 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt2 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge6 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge8 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogH2 = N3.frac (1223591315847468069471989851762553254301952777456349369722182308849541212064) (6117923701825549027554153088441183469136822169950604589522443568137818689695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P00LogH3 = N3.frac (36346123488328071878430447184997756883564074919073) (254421375637153006556824576989401023898742056377211) := rfl
  have hInt19 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (254421375637153006556824576989401023898742056377211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1223584740365109805510830617688236693827364433990120917904488713627563737939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36182578647626966025 : Int) * (36346123488328071878430447184997756883564074919073 : Int) * (1223584740365109805510830617688236693827364433990120917904488713627563737939 : Int) = (1315096471652792231846814863312094917668693245690363538719044395494825 : Int) * 4809284350817064100848649 * 254421375637153006556824576989401023898742056377211 := rfl
  have hBridge23 : ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH3) = N3.frac (1315096471652792231846814863312094917668693245690363538719044395494825) (1223584740365109805510830617688236693827364433990120917904488713627563737939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1223584740365109805510830617688236693827364433990120917904488713627563737939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6117923701825549027554153088441183469136822169950604589522443568137818689695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1223584740365109805510830617688236693827364433990120917904488713627563737939 + (1315096471652792231846814863312094917668693245690363538719044395494825 : Int) * 5) * (6117923701825549027554153088441183469136822169950604589522443568137818689695 : Int) = (1223591315847468069471989851762553254301952777456349369722182308849541212064 : Int) * 5 * 1223584740365109805510830617688236693827364433990120917904488713627563737939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH3)) = N3.frac (1223591315847468069471989851762553254301952777456349369722182308849541212064) (6117923701825549027554153088441183469136822169950604589522443568137818689695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6117923701825549027554153088441183469136822169950604589522443568137818689695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6117923701825549027554153088441183469136822169950604589522443568137818689695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1223591315847468069471989851762553254301952777456349369722182308849541212064 : Int) * 6117923701825549027554153088441183469136822169950604589522443568137818689695 = (1223591315847468069471989851762553254301952777456349369722182308849541212064 : Int) * 6117923701825549027554153088441183469136822169950604589522443568137818689695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH3)) = q11EdgeS004G017082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 2 3 q11EdgeS004G017082P00LogH3 q11EdgeS004G017082P00LogH2 q11EdgeS004G017082P00LogH3_exact hBridge32
theorem q11EdgeS004G017082P00LogH1_exact : hsum (q11EdgeS004G017082P00LogY ^ 2) 1 5 = q11EdgeS004G017082P00LogH1 := by
  have hBridge1 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt2 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge6 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge8 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogH1 = N3.frac (5884593507349893962001965333879343930389741165497660260671236182176104557041118624575707754207069771) (17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P00LogH2 = N3.frac (1223591315847468069471989851762553254301952777456349369722182308849541212064) (6117923701825549027554153088441183469136822169950604589522443568137818689695) := rfl
  have hInt19 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6117923701825549027554153088441183469136822169950604589522443568137818689695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5884566943736483039373327526115861840950529461834832043695738921420761097116523497713083228538194411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36182578647626966025 : Int) * (1223591315847468069471989851762553254301952777456349369722182308849541212064 : Int) * (5884566943736483039373327526115861840950529461834832043695738921420761097116523497713083228538194411 : Int) = (8854537803640876212602587827363146403901220942738991832420251781153308198375620874841889625120 : Int) * 4809284350817064100848649 * 6117923701825549027554153088441183469136822169950604589522443568137818689695 := rfl
  have hBridge23 : ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH2) = N3.frac (8854537803640876212602587827363146403901220942738991832420251781153308198375620874841889625120) (5884566943736483039373327526115861840950529461834832043695738921420761097116523497713083228538194411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5884566943736483039373327526115861840950529461834832043695738921420761097116523497713083228538194411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5884566943736483039373327526115861840950529461834832043695738921420761097116523497713083228538194411 + (8854537803640876212602587827363146403901220942738991832420251781153308198375620874841889625120 : Int) * 3) * (17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233 : Int) = (5884593507349893962001965333879343930389741165497660260671236182176104557041118624575707754207069771 : Int) * 3 * 5884566943736483039373327526115861840950529461834832043695738921420761097116523497713083228538194411 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH2)) = N3.frac (5884593507349893962001965333879343930389741165497660260671236182176104557041118624575707754207069771) (17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5884593507349893962001965333879343930389741165497660260671236182176104557041118624575707754207069771 : Int) * 17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233 = (5884593507349893962001965333879343930389741165497660260671236182176104557041118624575707754207069771 : Int) * 17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH2)) = q11EdgeS004G017082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 1 4 q11EdgeS004G017082P00LogH2 q11EdgeS004G017082P00LogH1 q11EdgeS004G017082P00LogH2_exact hBridge32
theorem q11EdgeS004G017082P00LogH0_exact : hsum (q11EdgeS004G017082P00LogY ^ 2) 0 6 = q11EdgeS004G017082P00LogH0 := by
  have hBridge1 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt2 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge6 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge8 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P00LogH0 = N3.frac (28300626687103063138249985646242940047407327867205192979632152470984624994977803347847581205507087343823103964418921322544164) (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P00LogH1 = N3.frac (5884593507349893962001965333879343930389741165497660260671236182176104557041118624575707754207069771) (17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233) := rfl
  have hInt19 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36182578647626966025 : Int) * (5884593507349893962001965333879343930389741165497660260671236182176104557041118624575707754207069771 : Int) * (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 : Int) = (70973255796334183675763503854394949539219677725412289331844819790910810506736833456893156242629581971613554466073843425 : Int) * 4809284350817064100848649 * 17653700831209449118119982578347585522851588385504496131087216764262283291349570493139249685614583233 := rfl
  have hBridge23 : ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH1) = N3.frac (70973255796334183675763503854394949539219677725412289331844819790910810506736833456893156242629581971613554466073843425) (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 + (70973255796334183675763503854394949539219677725412289331844819790910810506736833456893156242629581971613554466073843425 : Int) * 1) * (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 : Int) = (28300626687103063138249985646242940047407327867205192979632152470984624994977803347847581205507087343823103964418921322544164 : Int) * 1 * 28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH1)) = N3.frac (28300626687103063138249985646242940047407327867205192979632152470984624994977803347847581205507087343823103964418921322544164) (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28300626687103063138249985646242940047407327867205192979632152470984624994977803347847581205507087343823103964418921322544164 : Int) * 28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 = (28300626687103063138249985646242940047407327867205192979632152470984624994977803347847581205507087343823103964418921322544164 : Int) * 28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P00LogY ^ 2) * q11EdgeS004G017082P00LogH1)) = q11EdgeS004G017082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 0 5 q11EdgeS004G017082P00LogH1 q11EdgeS004G017082P00LogH0 q11EdgeS004G017082P00LogH1_exact hBridge32
theorem q11EdgeS004G017082P00LogP0_exact : (q11EdgeS004G017082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P00LogP0 := by
  have hBridge1 : q11EdgeS004G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P00LogP1_exact : (q11EdgeS004G017082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P00LogP1 := by
  have hBridge1 : q11EdgeS004G017082P00LogP1 = N3.frac (36182578647626966025) (4809284350817064100848649) := rfl
  have hBridge2 : q11EdgeS004G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt4 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge8 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge10 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36182578647626966025 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 1 * 4809284350817064100848649 := rfl
  have hBridge15 : (q11EdgeS004G017082P00LogP0 * (q11EdgeS004G017082P00LogY ^ 2)) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36182578647626966025 : Int) * 4809284350817064100848649 = (36182578647626966025 : Int) * 4809284350817064100848649 := rfl
  have hBridge19 : (q11EdgeS004G017082P00LogP0 * (q11EdgeS004G017082P00LogY ^ 2)) = q11EdgeS004G017082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 0 q11EdgeS004G017082P00LogP0 q11EdgeS004G017082P00LogP1 q11EdgeS004G017082P00LogP0_exact hBridge19
theorem q11EdgeS004G017082P00LogP2_exact : (q11EdgeS004G017082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P00LogP2 := by
  have hBridge1 : q11EdgeS004G017082P00LogP2 = N3.frac (1309178997591710845626512022746504300625) (23129215967013909686984052453581911263522005125201) := rfl
  have hBridge2 : q11EdgeS004G017082P00LogP1 = N3.frac (36182578647626966025) (4809284350817064100848649) := rfl
  have hBridge3 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt4 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge8 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge10 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge9.trans hBridge8
  have hInt11 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23129215967013909686984052453581911263522005125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36182578647626966025 : Int) * (36182578647626966025 : Int) * (23129215967013909686984052453581911263522005125201 : Int) = (1309178997591710845626512022746504300625 : Int) * 4809284350817064100848649 * 4809284350817064100848649 := rfl
  have hBridge15 : (q11EdgeS004G017082P00LogP1 * (q11EdgeS004G017082P00LogY ^ 2)) = N3.frac (1309178997591710845626512022746504300625) (23129215967013909686984052453581911263522005125201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23129215967013909686984052453581911263522005125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23129215967013909686984052453581911263522005125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1309178997591710845626512022746504300625 : Int) * 23129215967013909686984052453581911263522005125201 = (1309178997591710845626512022746504300625 : Int) * 23129215967013909686984052453581911263522005125201 := rfl
  have hBridge19 : (q11EdgeS004G017082P00LogP1 * (q11EdgeS004G017082P00LogY ^ 2)) = q11EdgeS004G017082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 1 q11EdgeS004G017082P00LogP1 q11EdgeS004G017082P00LogP2 q11EdgeS004G017082P00LogP1_exact hBridge19
theorem q11EdgeS004G017082P00LogP3_exact : (q11EdgeS004G017082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P00LogP3 := by
  have hBridge1 : q11EdgeS004G017082P00LogP3 = N3.frac (47369472044183512019297706773148287679203879138383261265625) (111234976396828164137348237971657881257033130362738265264044428511596703449) := rfl
  have hBridge2 : q11EdgeS004G017082P00LogP2 = N3.frac (1309178997591710845626512022746504300625) (23129215967013909686984052453581911263522005125201) := rfl
  have hBridge3 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt4 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge8 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge10 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge9.trans hBridge8
  have hInt11 : (23129215967013909686984052453581911263522005125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111234976396828164137348237971657881257033130362738265264044428511596703449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1309178997591710845626512022746504300625 : Int) * (36182578647626966025 : Int) * (111234976396828164137348237971657881257033130362738265264044428511596703449 : Int) = (47369472044183512019297706773148287679203879138383261265625 : Int) * 23129215967013909686984052453581911263522005125201 * 4809284350817064100848649 := rfl
  have hBridge15 : (q11EdgeS004G017082P00LogP2 * (q11EdgeS004G017082P00LogY ^ 2)) = N3.frac (47369472044183512019297706773148287679203879138383261265625) (111234976396828164137348237971657881257033130362738265264044428511596703449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111234976396828164137348237971657881257033130362738265264044428511596703449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111234976396828164137348237971657881257033130362738265264044428511596703449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47369472044183512019297706773148287679203879138383261265625 : Int) * 111234976396828164137348237971657881257033130362738265264044428511596703449 = (47369472044183512019297706773148287679203879138383261265625 : Int) * 111234976396828164137348237971657881257033130362738265264044428511596703449 := rfl
  have hBridge19 : (q11EdgeS004G017082P00LogP2 * (q11EdgeS004G017082P00LogY ^ 2)) = q11EdgeS004G017082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 2 q11EdgeS004G017082P00LogP2 q11EdgeS004G017082P00LogP3 q11EdgeS004G017082P00LogP2_exact hBridge19
theorem q11EdgeS004G017082P00LogP4_exact : (q11EdgeS004G017082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P00LogP4 := by
  have hBridge1 : q11EdgeS004G017082P00LogP4 = N3.frac (1713949647735236832132799417927461313253351821933821878439797898351620375390625) (534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401) := rfl
  have hBridge2 : q11EdgeS004G017082P00LogP3 = N3.frac (47369472044183512019297706773148287679203879138383261265625) (111234976396828164137348237971657881257033130362738265264044428511596703449) := rfl
  have hBridge3 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt4 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge8 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge10 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge9.trans hBridge8
  have hInt11 : (111234976396828164137348237971657881257033130362738265264044428511596703449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47369472044183512019297706773148287679203879138383261265625 : Int) * (36182578647626966025 : Int) * (534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401 : Int) = (1713949647735236832132799417927461313253351821933821878439797898351620375390625 : Int) * 111234976396828164137348237971657881257033130362738265264044428511596703449 * 4809284350817064100848649 := rfl
  have hBridge15 : (q11EdgeS004G017082P00LogP3 * (q11EdgeS004G017082P00LogY ^ 2)) = N3.frac (1713949647735236832132799417927461313253351821933821878439797898351620375390625) (534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1713949647735236832132799417927461313253351821933821878439797898351620375390625 : Int) * 534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401 = (1713949647735236832132799417927461313253351821933821878439797898351620375390625 : Int) * 534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401 := rfl
  have hBridge19 : (q11EdgeS004G017082P00LogP3 * (q11EdgeS004G017082P00LogY ^ 2)) = q11EdgeS004G017082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 3 q11EdgeS004G017082P00LogP3 q11EdgeS004G017082P00LogP4 q11EdgeS004G017082P00LogP3_exact hBridge19
theorem q11EdgeS004G017082P00LogP5_exact : (q11EdgeS004G017082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P00LogP5 := by
  have hBridge1 : q11EdgeS004G017082P00LogP5 = N3.frac (62015117927252740309506863376512084231019599891392983555661617228076249182591821888052042978515625) (2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249) := rfl
  have hBridge2 : q11EdgeS004G017082P00LogP4 = N3.frac (1713949647735236832132799417927461313253351821933821878439797898351620375390625) (534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401) := rfl
  have hBridge3 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt4 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge8 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge10 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge9.trans hBridge8
  have hInt11 : (534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1713949647735236832132799417927461313253351821933821878439797898351620375390625 : Int) * (36182578647626966025 : Int) * (2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249 : Int) = (62015117927252740309506863376512084231019599891392983555661617228076249182591821888052042978515625 : Int) * 534960631248771185397575229646896530995502678348621094881430811038251008828774863428462111685290401 * 4809284350817064100848649 := rfl
  have hBridge15 : (q11EdgeS004G017082P00LogP4 * (q11EdgeS004G017082P00LogY ^ 2)) = N3.frac (62015117927252740309506863376512084231019599891392983555661617228076249182591821888052042978515625) (2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62015117927252740309506863376512084231019599891392983555661617228076249182591821888052042978515625 : Int) * 2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249 = (62015117927252740309506863376512084231019599891392983555661617228076249182591821888052042978515625 : Int) * 2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249 := rfl
  have hBridge19 : (q11EdgeS004G017082P00LogP4 * (q11EdgeS004G017082P00LogY ^ 2)) = q11EdgeS004G017082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 4 q11EdgeS004G017082P00LogP4 q11EdgeS004G017082P00LogP5 q11EdgeS004G017082P00LogP4_exact hBridge19
theorem q11EdgeS004G017082P00LogP6_exact : (q11EdgeS004G017082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P00LogP6 := by
  have hBridge1 : q11EdgeS004G017082P00LogP6 = N3.frac (2243866881744683272871755095669141248076145049883586826127701258086862552960456543110378168465825717260228476806640625) (12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601) := rfl
  have hBridge2 : q11EdgeS004G017082P00LogP5 = N3.frac (62015117927252740309506863376512084231019599891392983555661617228076249182591821888052042978515625) (2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249) := rfl
  have hBridge3 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hInt4 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge8 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge10 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge9.trans hBridge8
  have hInt11 : (2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62015117927252740309506863376512084231019599891392983555661617228076249182591821888052042978515625 : Int) * (36182578647626966025 : Int) * (12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601 : Int) = (2243866881744683272871755095669141248076145049883586826127701258086862552960456543110378168465825717260228476806640625 : Int) * 2572777792167933345824209989339916877496162604320678869758438238742257644015208782819465846577349519476466577351314113518249 * 4809284350817064100848649 := rfl
  have hBridge15 : (q11EdgeS004G017082P00LogP5 * (q11EdgeS004G017082P00LogY ^ 2)) = N3.frac (2243866881744683272871755095669141248076145049883586826127701258086862552960456543110378168465825717260228476806640625) (12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2243866881744683272871755095669141248076145049883586826127701258086862552960456543110378168465825717260228476806640625 : Int) * 12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601 = (2243866881744683272871755095669141248076145049883586826127701258086862552960456543110378168465825717260228476806640625 : Int) * 12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601 := rfl
  have hBridge19 : (q11EdgeS004G017082P00LogP5 * (q11EdgeS004G017082P00LogY ^ 2)) = q11EdgeS004G017082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00LogY ^ 2) 5 q11EdgeS004G017082P00LogP5 q11EdgeS004G017082P00LogP6 q11EdgeS004G017082P00LogP5_exact hBridge19
def q11EdgeS004G017082P00LogPositive : QI := ⟨((189776882467 : Rat) / 137438953472), ((759107529869 : Rat) / 549755813888)⟩
theorem q11EdgeS004G017082P00LogPositive_exact : logPos q11EdgeS004G017082P00LogArgument q11EdgeS004G017082P00LogK = q11EdgeS004G017082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P00LogArgument q11EdgeS004G017082P00LogK q11EdgeS004G017082P00LogDown q11EdgeS004G017082P00LogUp q11EdgeS004G017082P00LogY q11EdgeS004G017082P00LogH0 q11EdgeS004G017082P00LogP6 q11EdgeS004G017082P00LogPositive
    q11EdgeS004G017082P00LogDown_exact q11EdgeS004G017082P00LogUp_exact q11EdgeS004G017082P00LogY_exact q11EdgeS004G017082P00LogH0_exact q11EdgeS004G017082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P00LogDown = N3.frac (1093496432131) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P00LogUp = N3.frac (273374108033) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G017082P00LogY = N3.frac (-6015195645) (2193008059907) := rfl
  have hBridge7 : q11EdgeS004G017082P00LogH0 = N3.frac (28300626687103063138249985646242940047407327867205192979632152470984624994977803347847581205507087343823103964418921322544164) (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739) := rfl
  have hBridge8 : q11EdgeS004G017082P00LogP6 = N3.frac (2243866881744683272871755095669141248076145049883586826127701258086862552960456543110378168465825717260228476806640625) (12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1093496432131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093496432130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2193008059907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193008059906 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6015195645 : Int) * 1 < (0 : Int) * 2193008059907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6015195644 rfl
  have hBridge16 : q11EdgeS004G017082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082P00LogY) = N3.frac (6015195645) (2193008059907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6015195645) (2193008059907))
  have hInt18 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6015195645 : Int) * (28300626687103063138249985646242940047407327867205192979632152470984624994977803347847581205507087343823103964418921322544164 : Int) * (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 : Int) = (-170233806399033123055361346580593043585160652127899815132467897245442705131748629569639190591150081807199352617154930494965295612965780 : Int) * 2193008059907 * 28300555713847266804066309882739085652457788647527467567342820626164834084167296611014124312350844714241132350864455248700739 := rfl
  have hBridge22 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0) = N3.frac (-170233806399033123055361346580593043585160652127899815132467897245442705131748629569639190591150081807199352617154930494965295612965780) (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-170233806399033123055361346580593043585160652127899815132467897245442705131748629569639190591150081807199352617154930494965295612965780 : Int) * (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 : Int) = (-340467612798066246110722693161186087170321304255799630264935794490885410263497259139278381182300163614398705234309860989930591225931560 : Int) * 1 * 62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) = N3.frac (-340467612798066246110722693161186087170321304255799630264935794490885410263497259139278381182300163614398705234309860989930591225931560) (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27134571129990681902230109171838774241107177064464411373899470633978585524407359801050249810156136579796617955335740004902498448844161570857297683162651033969107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6015195645 : Int) * (2243866881744683272871755095669141248076145049883586826127701258086862552960456543110378168465825717260228476806640625 : Int) * (27134571129990681902230109171838774241107177064464411373899470633978585524407359801050249810156136579796617955335740004902498448844161570857297683162651033969107 : Int) = (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125 : Int) * 2193008059907 * 12373219974002918785356575761457500428394560758844226739628117792127038730115371487941991129086293351243607940502232145635254089484851323884048495601 := rfl
  have hBridge32 : ((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) = N3.frac (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125) (27134571129990681902230109171838774241107177064464411373899470633978585524407359801050249810156136579796617955335740004902498448844161570857297683162651033969107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2193008059907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6015195645 : Int) * (-6015195645 : Int) * (4809284350817064100848649 : Int) = (36182578647626966025 : Int) * 2193008059907 * 2193008059907 := rfl
  have hBridge37 : (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) = N3.frac (36182578647626966025) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082P00LogY ^ 2) = (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogY) := pow_two q11EdgeS004G017082P00LogY
  have hBridge39 : (q11EdgeS004G017082P00LogY ^ 2) = N3.frac (36182578647626966025) (4809284350817064100848649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4809284350817064100848649 - (36182578647626966025 : Int) * 1) * (4809284350817064100848649 : Int) = (4809248168238416473882624 : Int) * 1 * 4809284350817064100848649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2)) = N3.frac (4809248168238416473882624) (4809284350817064100848649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27134571129990681902230109171838774241107177064464411373899470633978585524407359801050249810156136579796617955335740004902498448844161570857297683162651033969107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4809284350817064100848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (27134366983451953387424283961554458848614934000731379525171613678339457569354747328699415548326254057242542641936154655001355335033322727086925996322440486060032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4809248168238416473882624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125 : Int) * 4809284350817064100848649 * (27134366983451953387424283961554458848614934000731379525171613678339457569354747328699415548326254057242542641936154655001355335033322727086925996322440486060032 : Int) = (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125 : Int) * 27134571129990681902230109171838774241107177064464411373899470633978585524407359801050249810156136579796617955335740004902498448844161570857297683162651033969107 * (4809248168238416473882624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))) = N3.frac (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125) (27134366983451953387424283961554458848614934000731379525171613678339457569354747328699415548326254057242542641936154655001355335033322727086925996322440486060032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27134366983451953387424283961554458848614934000731379525171613678339457569354747328699415548326254057242542641936154655001355335033322727086925996322440486060032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125 : Int) * (13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016 : Int) = (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125 : Int) * 1 * 27134366983451953387424283961554458848614934000731379525171613678339457569354747328699415548326254057242542641936154655001355335033322727086925996322440486060032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2)))) = N3.frac (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125) (13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G017082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((273374108033 : Int) * 1099511627776 - (1093496432131 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G017082P00LogUp - q11EdgeS004G017082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1093496432131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1093496432131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1093496432131 : Int) = (1 : Int) * 1099511627776 * (1093496432131 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082P00LogUp - q11EdgeS004G017082P00LogDown) / q11EdgeS004G017082P00LogDown) = N3.frac (1) (1093496432131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-340467612798066246110722693161186087170321304255799630264935794490885410263497259139278381182300163614398705234309860989930591225931560 : Int) * 13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016 - (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125 : Int) * 62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273) * (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) = (-818696621596803267882589869569053076692614208933119827740227297736187538697947434465318566459309310356176718779904162635587946200811357926644278582532629466095 : Int) * 62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 * 13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) = N3.frac (-818696621596803267882589869569053076692614208933119827740227297736187538697947434465318566459309310356176718779904162635587946200811357926644278582532629466095) (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-818696621596803267882589869569053076692614208933119827740227297736187538697947434465318566459309310356176718779904162635587946200811357926644278582532629466095 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176) * (71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 : Int) = (98262077835964051784594374407590167865143232440763092504338680386122088861504398953817223533767265073842037135317489353230200866609290521340973530531089098546647915529888834117 : Int) * 149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) + ((q11EdgeS004G017082P00LogK : Rat) * L2.lo)) = N3.frac (98262077835964051784594374407590167865143232440763092504338680386122088861504398953817223533767265073842037135317489353230200866609290521340973530531089098546647915529888834117) (71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-340467612798066246110722693161186087170321304255799630264935794490885410263497259139278381182300163614398705234309860989930591225931560 : Int) * 13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016 + (13497298295030348824882527894975576796317492332448059233502720821505116660281320055329301513258711185792727665392288194580078125 : Int) * 62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273) * (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) = (-818696621596803267882589869568756136130123541258972412126537835046668553866633577162181506601236197789650529738686918002296254554723917918005648242251867747345 : Int) * 62063346780314158028900062534526302893775554348125661102351343932550845716908270286537100806003046445090571470548073019279630816827171273 * 13567183491725976693712141980777229424307467000365689762585806839169728784677373664349707774163127028621271320968077327500677667516661363543462998161220243030016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) = N3.frac (-818696621596803267882589869568756136130123541258972412126537835046668553866633577162181506601236197789650529738686918002296254554723917918005648242251867747345) (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1093496432131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-818696621596803267882589869568756136130123541258972412126537835046668553866633577162181506601236197789650529738686918002296254554723917918005648242251867747345 : Int) * 1093496432131 + (1 : Int) * 149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176) * (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) = (-818696621460324524995290692434726521313793126267327654167129034620183648449953174110015006703582234498802107360173989119631498938147410097345697086168315589649 : Int) * 149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 * 1093496432131 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) + ((q11EdgeS004G017082P00LogUp - q11EdgeS004G017082P00LogDown) / q11EdgeS004G017082P00LogDown)) = N3.frac (-818696621460324524995290692434726521313793126267327654167129034620183648449953174110015006703582234498802107360173989119631498938147410097345697086168315589649) (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-818696621460324524995290692434726521313793126267327654167129034620183648449953174110015006703582234498802107360173989119631498938147410097345697086168315589649 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176) * (71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 : Int) = (98262077836029129920650214525021950607948946192671819778712623017425899488976743357473724156048639669709703466823893737912677108829197160933293729630501474890566804556314598843 : Int) * 149239018408985743630833561788549523667382137004022587388443875230867016631451110307846785515794397314833984530648850602507454342683274998978092979773422673330176 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) + ((q11EdgeS004G017082P00LogUp - q11EdgeS004G017082P00LogDown) / q11EdgeS004G017082P00LogDown)) + ((q11EdgeS004G017082P00LogK : Rat) * L2.hi)) = N3.frac (98262077836029129920650214525021950607948946192671819778712623017425899488976743357473724156048639669709703466823893737912677108829197160933293729630501474890566804556314598843) (71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1518215059736 : Int) * 71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 ≤ (98262077835964051784594374407590167865143232440763092504338680386122088861504398953817223533767265073842037135317489353230200866609290521340973530531089098546647915529888834117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61643067198429366100581940476256441278436316695843315079045550232577200567856600549707935014661120190216026033853971616877891980158080963413088117280614304625421580309513633792 rfl
  have hInt115 : (98262077835964051784594374407590167865143232440763092504338680386122088861504398953817223533767265073842037135317489353230200866609290521340973530531089098546647915529888834117 : Int) * 1099511627776 < ((1518215059736 : Int)+1) * 71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9519642232735253169186565473025977767671040808058446638008757338293683674893143058693738071407222645607979346132243308176398001056096644589618877621721183374578419690486366207 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) + ((q11EdgeS004G017082P00LogK : Rat) * L2.lo))) = N3.frac (1518215059736) 1099511627776 := root129_rdn_cert (1518215059736 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1518215059738 : Int)-1) * 71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 < (98262077836029129920650214525021950607948946192671819778712623017425899488976743357473724156048639669709703466823893737912677108829197160933293729630501474890566804556314598843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62034525074649510779435870706870302907001911619282987225684678865471656012349862509857378517864748595429139825000890677480807047846054495809692281360852088984318033419376263167 rfl
  have hInt119 : (98262077836029129920650214525021950607948946192671819778712623017425899488976743357473724156048639669709703466823893737912677108829197160933293729630501474890566804556314598843 : Int) * 1099511627776 ≤ (1518215059738 : Int) * 71162709431164619269768505949282419046107357503901761717054307570870884242749743608401673086068342835824005379986214925054289981214177608002706994902335488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9128184356515108490332635242412116139105445884618774491369628705399228230399881098544294568203594240394865554985324247573482933368123112193014713541483399015681966580623736832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) + ((q11EdgeS004G017082P00LogUp - q11EdgeS004G017082P00LogDown) / q11EdgeS004G017082P00LogDown)) + ((q11EdgeS004G017082P00LogK : Rat) * L2.hi))) = N3.frac (1518215059738) 1099511627776 := root129_rup_cert (1518215059738 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082P00LogPositive.lo = N3.frac (189776882467) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G017082P00LogPositive.hi = N3.frac (759107529869) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1518215059736 : Int) * 137438953472 = (189776882467 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) + ((q11EdgeS004G017082P00LogK : Rat) * L2.lo))) = q11EdgeS004G017082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1518215059738 : Int) * 549755813888 = (759107529869 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082P00LogY * q11EdgeS004G017082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P00LogY) * q11EdgeS004G017082P00LogP6) / ((1 : Rat) - (q11EdgeS004G017082P00LogY ^ 2))))) + ((q11EdgeS004G017082P00LogUp - q11EdgeS004G017082P00LogDown) / q11EdgeS004G017082P00LogDown)) + ((q11EdgeS004G017082P00LogK : Rat) * L2.hi))) = q11EdgeS004G017082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082P00LogValue : QI := ⟨((189776882467 : Rat) / 137438953472), ((759107529869 : Rat) / 549755813888)⟩
theorem q11EdgeS004G017082P00LogValue_exact : logI q11EdgeS004G017082P00LogArgument = q11EdgeS004G017082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P00LogArgument q11EdgeS004G017082P00LogK q11EdgeS004G017082P00LogPositive q11EdgeS004G017082P00LogValue q11EdgeS004G017082P00LogK_exact q11EdgeS004G017082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P00LogArgument = N3.frac (500978444535697776599113017013474410698721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (500978444535697776599113017013474410698721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500978444535697776599113017013474410698720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P00LogPositive.lo = N3.frac (189776882467) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G017082P00LogPositive.hi = N3.frac (759107529869) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G017082P00LogValue.lo = N3.frac (189776882467) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G017082P00LogValue.hi = N3.frac (759107529869) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (189776882467 : Int) * 137438953472 = (189776882467 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G017082P00LogPositive.lo = q11EdgeS004G017082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (759107529869 : Int) * 549755813888 = (759107529869 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G017082P00LogPositive.hi = q11EdgeS004G017082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P00AtanMagnitude : Rat := ((218972682208790530437 : Rat) / 87836416487500000000)
def q11EdgeS004G017082P00AtanReduced : Rat := ((87836416487500000000 : Rat) / 218972682208790530437)
def q11EdgeS004G017082P00AtanRatio : Rat := ((-43299849233790530437 : Rat) / 525781780905081060874)
def q11EdgeS004G017082P00AtanDown : Rat := ((-90548378515 : Rat) / 1099511627776)
def q11EdgeS004G017082P00AtanUp : Rat := ((-45274189257 : Rat) / 549755813888)
def q11EdgeS004G017082P00AtanIndex : Nat := 2
theorem q11EdgeS004G017082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P00AtanArgument = q11EdgeS004G017082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P00AtanArgument = N3.frac (218972682208790530437) (87836416487500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt5 : (0 : Int) * 87836416487500000000 ≤ (218972682208790530437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218972682208790530437 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P00AtanMagnitude = N3.frac (218972682208790530437) (87836416487500000000) := rfl
  have hInt8 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (218972682208790530437 : Int) * 87836416487500000000 = (218972682208790530437 : Int) * 87836416487500000000 := rfl
  have hBridge11 : q11EdgeS004G017082P00AtanArgument = q11EdgeS004G017082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P00AtanMagnitude = q11EdgeS004G017082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P00AtanMagnitude = N3.frac (218972682208790530437) (87836416487500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt5 : (1 : Int) * 87836416487500000000 < (218972682208790530437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131136265721290530436 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87836416487500000000 * (218972682208790530437 : Int) = (87836416487500000000 : Int) * 1 * (218972682208790530437 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P00AtanMagnitude) = N3.frac (87836416487500000000) (218972682208790530437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P00AtanReduced = N3.frac (87836416487500000000) (218972682208790530437) := rfl
  have hInt14 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87836416487500000000 : Int) * 218972682208790530437 = (87836416487500000000 : Int) * 218972682208790530437 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P00AtanMagnitude) = q11EdgeS004G017082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P00AtanIndex_exact : atIdx q11EdgeS004G017082P00AtanReduced = q11EdgeS004G017082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P00AtanReduced = N3.frac (87836416487500000000) (218972682208790530437) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (218972682208790530437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218972682208790530436 rfl
  have hInt12 : (1 : Int) * 218972682208790530437 ≤ (87836416487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483718649691209469563 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (218972682208790530437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218972682208790530436 rfl
  have hInt24 : (3 : Int) * 218972682208790530437 ≤ (87836416487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45773285273628408689 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (218972682208790530437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218972682208790530436 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (87836416487500000000 : Int) * 8 < (5 : Int) * 218972682208790530437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392172079143952652184 rfl
  have hBridge37 : q11EdgeS004G017082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G017082P00AtanIndex]
theorem q11EdgeS004G017082P00AtanRatio_exact : (q11EdgeS004G017082P00AtanReduced - (q11EdgeS004G017082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P00AtanReduced * ((q11EdgeS004G017082P00AtanIndex : Rat) / 4)) = q11EdgeS004G017082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P00AtanReduced = N3.frac (87836416487500000000) (218972682208790530437) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G017082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437945364417581060874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87836416487500000000 : Int) * 2 - (1 : Int) * 218972682208790530437) * (437945364417581060874 : Int) = (-43299849233790530437 : Int) * 218972682208790530437 * 2 := rfl
  have hBridge16 : (q11EdgeS004G017082P00AtanReduced - ((q11EdgeS004G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-43299849233790530437) (437945364417581060874) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87836416487500000000 : Int) * (1 : Int) * (218972682208790530437 : Int) = (43918208243750000000 : Int) * 218972682208790530437 * 2 := rfl
  have hBridge22 : (q11EdgeS004G017082P00AtanReduced * ((q11EdgeS004G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (43918208243750000000) (218972682208790530437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 218972682208790530437 + (43918208243750000000 : Int) * 1) * (218972682208790530437 : Int) = (262890890452540530437 : Int) * 1 * 218972682208790530437 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P00AtanReduced * ((q11EdgeS004G017082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (262890890452540530437) (218972682208790530437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (437945364417581060874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (218972682208790530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (525781780905081060874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262890890452540530437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-43299849233790530437 : Int) * 218972682208790530437 * (525781780905081060874 : Int) = (-43299849233790530437 : Int) * 437945364417581060874 * (262890890452540530437 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P00AtanReduced - ((q11EdgeS004G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P00AtanReduced * ((q11EdgeS004G017082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-43299849233790530437) (525781780905081060874) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P00AtanRatio = N3.frac (-43299849233790530437) (525781780905081060874) := rfl
  have hInt35 : (525781780905081060874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (525781780905081060874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-43299849233790530437 : Int) * 525781780905081060874 = (-43299849233790530437 : Int) * 525781780905081060874 := rfl
  have hBridge38 : ((q11EdgeS004G017082P00AtanReduced - ((q11EdgeS004G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P00AtanReduced * ((q11EdgeS004G017082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P00AtanDown_exact : rdn q11EdgeS004G017082P00AtanRatio = q11EdgeS004G017082P00AtanDown := by
  have hBridge1 : q11EdgeS004G017082P00AtanRatio = N3.frac (-43299849233790530437) (525781780905081060874) := rfl
  have hInt2 : 0 < (525781780905081060874 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-90548378515 : Int) * 525781780905081060874 ≤ (-43299849233790530437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183666683376366103998 rfl
  have hInt4 : (-43299849233790530437 : Int) * 1099511627776 < ((-90548378515 : Int)+1) * 525781780905081060874 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342115097528714956875 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P00AtanRatio) = N3.frac (-90548378515) 1099511627776 := root129_rdn_cert (-90548378515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90548378515 : Int) * 1099511627776 = (-90548378515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P00AtanRatio) = q11EdgeS004G017082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P00AtanUp_exact : rup q11EdgeS004G017082P00AtanRatio = q11EdgeS004G017082P00AtanUp := by
  have hBridge1 : q11EdgeS004G017082P00AtanRatio = N3.frac (-43299849233790530437) (525781780905081060874) := rfl
  have hInt2 : 0 < (525781780905081060874 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-90548378514 : Int)-1) * 525781780905081060874 < (-43299849233790530437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183666683376366103997 rfl
  have hInt4 : (-43299849233790530437 : Int) * 1099511627776 ≤ (-90548378514 : Int) * 525781780905081060874 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342115097528714956876 rfl
  have hBridge5 : (rup q11EdgeS004G017082P00AtanRatio) = N3.frac (-90548378514) 1099511627776 := root129_rup_cert (-90548378514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P00AtanUp = N3.frac (-45274189257) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90548378514 : Int) * 549755813888 = (-45274189257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P00AtanRatio) = q11EdgeS004G017082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P00AtanH0 : Rat := ((255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS004G017082P00AtanH1 : Rat := ((70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553 : Rat) / (99 * 2 ^ 320))
def q11EdgeS004G017082P00AtanH2 : Rat := ((174074944649755008213812237653627944878659605045957040542761410909402768699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G017082P00AtanH3 : Rat := ((143929673692569934844236115854323110132920032234799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G017082P00AtanH4 : Rat := ((13224392936095659499320911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G017082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P00AtanP1 : Rat := ((8199008851695713605225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G017082P00AtanP2 : Rat := ((67223746150184664215485807113445167147300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G017082P00AtanP3 : Rat := ((551168089729509711978106290828877363685606132939233121445645765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G017082P00AtanP4 : Rat := ((4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G017082P00AtanP5 : Rat := ((37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G017082P00AtanP6 : Rat := ((303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G017082P00AtanH6_exact : hsum (-q11EdgeS004G017082P00AtanDown ^ 2) 6 0 = q11EdgeS004G017082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge8 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (-8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P00AtanH5_exact : hsum (-q11EdgeS004G017082P00AtanDown ^ 2) 5 1 = q11EdgeS004G017082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge8 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (-8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8199008851695713605225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH6)) = q11EdgeS004G017082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P00AtanDown ^ 2) 5 0 q11EdgeS004G017082P00AtanH6 q11EdgeS004G017082P00AtanH5 q11EdgeS004G017082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7d0a2b2dd0ac90bf : q11EdgeS004G017082P00AtanH4 = N3.frac (13224392936095659499320911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanH4_exact : hsum (-q11EdgeS004G017082P00AtanDown ^ 2) 4 2 = q11EdgeS004G017082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge8 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (-8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P00AtanH4 = N3.frac (13224392936095659499320911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d0a2b2dd0ac90bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8199008851695713605225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8199008851695713605225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH5) = N3.frac (-8199008851695713605225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8199008851695713605225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13224392936095659499320911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH5)) = N3.frac (13224392936095659499320911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13224392936095659499320911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13224392936095659499320911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH5)) = q11EdgeS004G017082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P00AtanDown ^ 2) 4 1 q11EdgeS004G017082P00AtanH5 q11EdgeS004G017082P00AtanH4 q11EdgeS004G017082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0bb7cb1d3f0e643a : q11EdgeS004G017082P00AtanH3 = N3.frac (143929673692569934844236115854323110132920032234799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanH3_exact : hsum (-q11EdgeS004G017082P00AtanDown ^ 2) 3 3 = q11EdgeS004G017082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge8 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (-8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P00AtanH3 = N3.frac (143929673692569934844236115854323110132920032234799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0bb7cb1d3f0e643a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P00AtanH4 = N3.frac (13224392936095659499320911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d0a2b2dd0ac90bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8199008851695713605225 : Int) * (13224392936095659499320911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-108426914741350579704097512084129830431041359975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH4) = N3.frac (-108426914741350579704097512084129830431041359975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-108426914741350579704097512084129830431041359975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143929673692569934844236115854323110132920032234799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH4)) = N3.frac (143929673692569934844236115854323110132920032234799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143929673692569934844236115854323110132920032234799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143929673692569934844236115854323110132920032234799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH4)) = q11EdgeS004G017082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P00AtanDown ^ 2) 3 2 q11EdgeS004G017082P00AtanH4 q11EdgeS004G017082P00AtanH3 q11EdgeS004G017082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7129822b6864db8a : q11EdgeS004G017082P00AtanH2 = N3.frac (174074944649755008213812237653627944878659605045957040542761410909402768699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanH2_exact : hsum (-q11EdgeS004G017082P00AtanDown ^ 2) 2 4 = q11EdgeS004G017082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge8 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (-8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P00AtanH2 = N3.frac (174074944649755008213812237653627944878659605045957040542761410909402768699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7129822b6864db8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P00AtanH3 = N3.frac (143929673692569934844236115854323110132920032234799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0bb7cb1d3f0e643a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8199008851695713605225 : Int) * (143929673692569934844236115854323110132920032234799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-168582952661008082986842983984197637652260148945847262255520603713317825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH3) = N3.frac (-168582952661008082986842983984197637652260148945847262255520603713317825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-168582952661008082986842983984197637652260148945847262255520603713317825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174074944649755008213812237653627944878659605045957040542761410909402768699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH3)) = N3.frac (174074944649755008213812237653627944878659605045957040542761410909402768699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174074944649755008213812237653627944878659605045957040542761410909402768699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174074944649755008213812237653627944878659605045957040542761410909402768699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH3)) = q11EdgeS004G017082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P00AtanDown ^ 2) 2 3 q11EdgeS004G017082P00AtanH3 q11EdgeS004G017082P00AtanH2 q11EdgeS004G017082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1475a8472d26722a : q11EdgeS004G017082P00AtanH1 = N3.frac (70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanH1_exact : hsum (-q11EdgeS004G017082P00AtanDown ^ 2) 1 5 = q11EdgeS004G017082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge8 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (-8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P00AtanH1 = N3.frac (70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1475a8472d26722a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P00AtanH2 = N3.frac (174074944649755008213812237653627944878659605045957040542761410909402768699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7129822b6864db8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8199008851695713605225 : Int) * (174074944649755008213812237653627944878659605045957040542761410909402768699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-285448402408356542929649523730328358364060043024061177233592805302783458329559000182435614570455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH2) = N3.frac (-285448402408356542929649523730328358364060043024061177233592805302783458329559000182435614570455) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-285448402408356542929649523730328358364060043024061177233592805302783458329559000182435614570455 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH2)) = N3.frac (70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH2)) = q11EdgeS004G017082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P00AtanDown ^ 2) 1 4 q11EdgeS004G017082P00AtanH2 q11EdgeS004G017082P00AtanH1 q11EdgeS004G017082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b528b74dbf226664 : q11EdgeS004G017082P00AtanH0 = N3.frac (255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanH0_exact : hsum (-q11EdgeS004G017082P00AtanDown ^ 2) 0 6 = q11EdgeS004G017082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge8 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (-8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P00AtanH0 = N3.frac (255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b528b74dbf226664
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P00AtanH1 = N3.frac (70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1475a8472d26722a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8199008851695713605225 : Int) * (70202123782981676176106066779864891423525189194745480231018780252830467492431579150575313254336553 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-575587834304504938770219373675501557087051425879831646859645096717977062257293014517355794446889706496888813653129289425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH1) = N3.frac (-575587834304504938770219373675501557087051425879831646859645096717977062257293014517355794446889706496888813653129289425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-575587834304504938770219373675501557087051425879831646859645096717977062257293014517355794446889706496888813653129289425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH1)) = N3.frac (255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P00AtanDown ^ 2)) * q11EdgeS004G017082P00AtanH1)) = q11EdgeS004G017082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P00AtanDown ^ 2) 0 5 q11EdgeS004G017082P00AtanH1 q11EdgeS004G017082P00AtanH0 q11EdgeS004G017082P00AtanH1_exact hBridge33
theorem q11EdgeS004G017082P00AtanP0_exact : (q11EdgeS004G017082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e03ae2e36d2b960a : q11EdgeS004G017082P00AtanP1 = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanP1_exact : (q11EdgeS004G017082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P00AtanP1 = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e03ae2e36d2b960a
  have hBridge2 : q11EdgeS004G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge10 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8199008851695713605225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P00AtanP0 * (q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8199008851695713605225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8199008851695713605225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P00AtanP0 * (q11EdgeS004G017082P00AtanDown ^ 2)) = q11EdgeS004G017082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00AtanDown ^ 2) 0 q11EdgeS004G017082P00AtanP0 q11EdgeS004G017082P00AtanP1 q11EdgeS004G017082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_add8a29523d4ef40 : q11EdgeS004G017082P00AtanP2 = N3.frac (67223746150184664215485807113445167147300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanP2_exact : (q11EdgeS004G017082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P00AtanP2 = N3.frac (67223746150184664215485807113445167147300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_add8a29523d4ef40
  have hBridge2 : q11EdgeS004G017082P00AtanP1 = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e03ae2e36d2b960a
  have hBridge3 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge10 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8199008851695713605225 : Int) * (8199008851695713605225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (67223746150184664215485807113445167147300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P00AtanP1 * (q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (67223746150184664215485807113445167147300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67223746150184664215485807113445167147300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (67223746150184664215485807113445167147300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P00AtanP1 * (q11EdgeS004G017082P00AtanDown ^ 2)) = q11EdgeS004G017082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00AtanDown ^ 2) 1 q11EdgeS004G017082P00AtanP1 q11EdgeS004G017082P00AtanP2 q11EdgeS004G017082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6804ebe152761dc : q11EdgeS004G017082P00AtanP3 = N3.frac (551168089729509711978106290828877363685606132939233121445645765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanP3_exact : (q11EdgeS004G017082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P00AtanP3 = N3.frac (551168089729509711978106290828877363685606132939233121445645765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6804ebe152761dc
  have hBridge2 : q11EdgeS004G017082P00AtanP2 = N3.frac (67223746150184664215485807113445167147300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_add8a29523d4ef40
  have hBridge3 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge10 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67223746150184664215485807113445167147300625 : Int) * (8199008851695713605225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (551168089729509711978106290828877363685606132939233121445645765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P00AtanP2 * (q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (551168089729509711978106290828877363685606132939233121445645765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551168089729509711978106290828877363685606132939233121445645765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (551168089729509711978106290828877363685606132939233121445645765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P00AtanP2 * (q11EdgeS004G017082P00AtanDown ^ 2)) = q11EdgeS004G017082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00AtanDown ^ 2) 2 q11EdgeS004G017082P00AtanP2 q11EdgeS004G017082P00AtanP3 q11EdgeS004G017082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80fccd20a00eb688 : q11EdgeS004G017082P00AtanP4 = N3.frac (4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanP4_exact : (q11EdgeS004G017082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P00AtanP4 = N3.frac (4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80fccd20a00eb688
  have hBridge2 : q11EdgeS004G017082P00AtanP3 = N3.frac (551168089729509711978106290828877363685606132939233121445645765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6804ebe152761dc
  have hBridge3 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge10 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (551168089729509711978106290828877363685606132939233121445645765625 : Int) * (8199008851695713605225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P00AtanP3 * (q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P00AtanP3 * (q11EdgeS004G017082P00AtanDown ^ 2)) = q11EdgeS004G017082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00AtanDown ^ 2) 3 q11EdgeS004G017082P00AtanP3 q11EdgeS004G017082P00AtanP4 q11EdgeS004G017082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_484136cf335cf96c : q11EdgeS004G017082P00AtanP5 = N3.frac (37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanP5_exact : (q11EdgeS004G017082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P00AtanP5 = N3.frac (37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_484136cf335cf96c
  have hBridge2 : q11EdgeS004G017082P00AtanP4 = N3.frac (4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80fccd20a00eb688
  have hBridge3 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge10 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4519032046464467463189647693516685325112641289497761544071732048537727026356224125390625 : Int) * (8199008851695713605225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P00AtanP4 * (q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P00AtanP4 * (q11EdgeS004G017082P00AtanDown ^ 2)) = q11EdgeS004G017082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00AtanDown ^ 2) 4 q11EdgeS004G017082P00AtanP4 q11EdgeS004G017082P00AtanP5 q11EdgeS004G017082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c9bbb10a9866eef : q11EdgeS004G017082P00AtanP6 = N3.frac (303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanP6_exact : (q11EdgeS004G017082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P00AtanP6 = N3.frac (303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c9bbb10a9866eef
  have hBridge2 : q11EdgeS004G017082P00AtanP5 = N3.frac (37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_484136cf335cf96c
  have hBridge3 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90548378515 : Int) * (-90548378515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8199008851695713605225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P00AtanDown ^ 2) = (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanDown) := pow_two q11EdgeS004G017082P00AtanDown
  have hBridge10 : (q11EdgeS004G017082P00AtanDown ^ 2) = N3.frac (8199008851695713605225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37051583750058764064866542504390418071534457510806167145270238258254692926014948641950675488815509180166015625 : Int) * (8199008851695713605225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P00AtanP5 * (q11EdgeS004G017082P00AtanDown ^ 2)) = N3.frac (303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P00AtanP5 * (q11EdgeS004G017082P00AtanDown ^ 2)) = q11EdgeS004G017082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P00AtanDown ^ 2) 5 q11EdgeS004G017082P00AtanP5 q11EdgeS004G017082P00AtanP6 q11EdgeS004G017082P00AtanP5_exact hBridge19
def q11EdgeS004G017082P00AtanSeries : QI := ⟨((-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305 : Rat) / (1287 * 2 ^ 520)), ((-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS004G017082P00AtanShifted : QI := ⟨((803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459 : Rat) / (613689422607421875 * 2 ^ 520)), ((160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G017082P00AtanPositive : QI := ⟨((501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343 : Rat) / (122737884521484375 * 2 ^ 520)), ((2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G017082P00AtanValue : QI := ⟨((1307667394823 : Rat) / 1099511627776), ((1307667394825 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3d46c946e2e57c64 : q11EdgeS004G017082P00AtanSeries.lo = N3.frac (-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0267f28dc7b0c15 : q11EdgeS004G017082P00AtanSeries.hi = N3.frac (-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanSeries_exact : atser q11EdgeS004G017082P00AtanRatio = q11EdgeS004G017082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P00AtanRatio q11EdgeS004G017082P00AtanDown q11EdgeS004G017082P00AtanUp q11EdgeS004G017082P00AtanH0 q11EdgeS004G017082P00AtanP6 q11EdgeS004G017082P00AtanSeries
    q11EdgeS004G017082P00AtanDown_exact q11EdgeS004G017082P00AtanUp_exact q11EdgeS004G017082P00AtanH0_exact q11EdgeS004G017082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P00AtanDown = N3.frac (-90548378515) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P00AtanUp = N3.frac (-45274189257) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G017082P00AtanH0 = N3.frac (255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b528b74dbf226664
  have hBridge7 : q11EdgeS004G017082P00AtanP6 = N3.frac (303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c9bbb10a9866eef
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-90548378515 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90548378514 rfl
  have hBridge11 : q11EdgeS004G017082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-90548378515 : Int) * (255067150096299445437165778654622674001553822064213296123375631200806137517409985253817534180286755605657525211648872554799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-23095916853662040886229076574423481339994145178415344173075198793497638113061581747203238433700555397822375668322537599364934931743485 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanH0) = N3.frac (-23095916853662040886229076574423481339994145178415344173075198793497638113061581747203238433700555397822375668322537599364934931743485) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G017082P00AtanDown) = N3.frac (90548378515) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-90548378515) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (90548378515 : Int) * (303786263136076869248010928180440722172311526430075421952113624207108954878228749105497182350161833395200792815406679669492431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (27507353542102879308805056935739026730778417147687895986918324648993768400159912506759526534708430961775008972277536554372555798123074951171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G017082P00AtanDown) * q11EdgeS004G017082P00AtanP6) = N3.frac (27507353542102879308805056935739026730778417147687895986918324648993768400159912506759526534708430961775008972277536554372555798123074951171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27507353542102879308805056935739026730778417147687895986918324648993768400159912506759526534708430961775008972277536554372555798123074951171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (27507353542102879308805056935739026730778417147687895986918324648993768400159912506759526534708430961775008972277536554372555798123074951171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G017082P00AtanDown) * q11EdgeS004G017082P00AtanP6) / (13 : Rat)) = N3.frac (27507353542102879308805056935739026730778417147687895986918324648993768400159912506759526534708430961775008972277536554372555798123074951171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-23095916853662040886229076574423481339994145178415344173075198793497638113061581747203238433700555397822375668322537599364934931743485 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (27507353542102879308805056935739026730778417147687895986918324648993768400159912506759526534708430961775008972277536554372555798123074951171875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanH0) - (((-q11EdgeS004G017082P00AtanDown) * q11EdgeS004G017082P00AtanP6) / (13 : Rat))) = N3.frac (-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-23095916853662040886229076574423481339994145178415344173075198793497638113061581747203238433700555397822375668322537599364934931743485 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (27507353542102879308805056935739026730778417147687895986918324648993768400159912506759526534708430961775008972277536554372555798123074951171875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-362976252756838509923780866852895568542277331367548559602289684834479802775325803740705328949643129969812249054519744215796978206051578751580679940853438408055 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanH0) + (((-q11EdgeS004G017082P00AtanDown) * q11EdgeS004G017082P00AtanP6) / (13 : Rat))) = N3.frac (-362976252756838509923780866852895568542277331367548559602289684834479802775325803740705328949643129969812249054519744215796978206051578751580679940853438408055) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-45274189257 : Int) * 1099511627776 - (-90548378515 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G017082P00AtanUp - q11EdgeS004G017082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-362976252756838509923780866852895568542277331367548559602289684834479802775325803740705328949643129969812249054519744215796978206051578751580679940853438408055 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanH0) + (((-q11EdgeS004G017082P00AtanDown) * q11EdgeS004G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P00AtanUp - q11EdgeS004G017082P00AtanDown)) = N3.frac (-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G017082P00AtanSeries.lo = N3.frac (-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d46c946e2e57c64
  have hBridge53 : q11EdgeS004G017082P00AtanSeries.hi = N3.frac (-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0267f28dc7b0c15
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanH0) - (((-q11EdgeS004G017082P00AtanDown) * q11EdgeS004G017082P00AtanP6) / (13 : Rat))) = q11EdgeS004G017082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G017082P00AtanDown * q11EdgeS004G017082P00AtanH0) + (((-q11EdgeS004G017082P00AtanDown) * q11EdgeS004G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P00AtanUp - q11EdgeS004G017082P00AtanDown)) = q11EdgeS004G017082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6f6c5d3406178c25 : q11EdgeS004G017082P00AtanShifted.lo = N3.frac (803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51ec96d7a729f135 : q11EdgeS004G017082P00AtanShifted.hi = N3.frac (160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanShifted_exact : atanS q11EdgeS004G017082P00AtanReduced = q11EdgeS004G017082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P00AtanReduced q11EdgeS004G017082P00AtanRatio q11EdgeS004G017082P00AtanIndex q11EdgeS004G017082P00AtanSeries q11EdgeS004G017082P00AtanShifted
    q11EdgeS004G017082P00AtanIndex_exact q11EdgeS004G017082P00AtanRatio_exact q11EdgeS004G017082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P00AtanSeries.lo = N3.frac (-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d46c946e2e57c64
  have hBridge9 : q11EdgeS004G017082P00AtanSeries.hi = N3.frac (-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0267f28dc7b0c15
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-362976252756843956379782203222998711943550607694841253728884927037885212603606304506848560612319468356066121323850175667573489158289344517628708309693770439305 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G017082P00AtanSeries.lo) = N3.frac (803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-362976252752820819539524184851107452907533526332050113792679866963324067768287950312844290596548296015169534887637046955443727882385137206881435917664242951543 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G017082P00AtanSeries.hi) = N3.frac (160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P00AtanShifted.lo = N3.frac (803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f6c5d3406178c25
  have hBridge21 : q11EdgeS004G017082P00AtanShifted.hi = N3.frac (160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51ec96d7a729f135
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G017082P00AtanSeries.lo) = q11EdgeS004G017082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G017082P00AtanSeries.hi) = q11EdgeS004G017082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_adaca84cd97f7818 : q11EdgeS004G017082P00AtanPositive.lo = N3.frac (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_113add8083bf9df9 : q11EdgeS004G017082P00AtanPositive.hi = N3.frac (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P00AtanPositive_exact : atanP q11EdgeS004G017082P00AtanMagnitude = q11EdgeS004G017082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P00AtanMagnitude q11EdgeS004G017082P00AtanReduced q11EdgeS004G017082P00AtanShifted q11EdgeS004G017082P00AtanPositive
    q11EdgeS004G017082P00AtanReduced_exact q11EdgeS004G017082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P00AtanMagnitude = N3.frac (218972682208790530437) (87836416487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt7 : (1 : Int) * 87836416487500000000 < (218972682208790530437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131136265721290530436 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P00AtanShifted.lo = N3.frac (803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f6c5d3406178c25
  have hBridge24 : q11EdgeS004G017082P00AtanShifted.hi = N3.frac (160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51ec96d7a729f135
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (160711842109121760764790181117297908978256314724213556865019735430469517229517885941635649138493195597084481600401085218439540355410492315686271321016048945317159542215973433 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P00AtanShifted.hi) = N3.frac (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (803559210543690422683873545592466552572361469342980160504069995545004216727412117129027966144637511565040168867703871069835158932144402819269330966830206032177671172228447459 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P00AtanShifted.lo) = N3.frac (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P00AtanPositive.lo = N3.frac (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adaca84cd97f7818
  have hBridge46 : q11EdgeS004G017082P00AtanPositive.hi = N3.frac (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_113add8083bf9df9
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P00AtanShifted.hi) = q11EdgeS004G017082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P00AtanShifted.lo) = q11EdgeS004G017082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P00AtanValue_exact : atanI q11EdgeS004G017082P00AtanArgument = q11EdgeS004G017082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P00AtanArgument q11EdgeS004G017082P00AtanMagnitude q11EdgeS004G017082P00AtanPositive q11EdgeS004G017082P00AtanValue
    q11EdgeS004G017082P00AtanMagnitude_exact q11EdgeS004G017082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P00AtanArgument = N3.frac (218972682208790530437) (87836416487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt7 : (0 : Int) * 87836416487500000000 ≤ (218972682208790530437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218972682208790530437 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P00AtanPositive.lo = N3.frac (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adaca84cd97f7818
  have hBridge10 : q11EdgeS004G017082P00AtanPositive.hi = N3.frac (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_113add8083bf9df9
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1307667394823 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 313130743310993384554681893833418578323603143115976372040500100883747545628088419008571495289591447956575390425659282270713776719487437513184570721827732982011596069475975168 rfl
  have hInt13 : (501041671561178151520151779678856332648298908530984344788916902474462401461473589847181663652932157302534856285251860336138437229153281838802407878372949458782409592988198343 : Int) * 1099511627776 < ((1307667394823 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 108154627925240074116015620148293432566678688209766066365999498190224873969193196204905365592752417068743725821557698868172484197968012572778810778924958217988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P00AtanPositive.lo) = N3.frac (1307667394823) 1099511627776 := root129_rdn_cert (1307667394823 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1307667394825 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1568509241975240494167071303959047733242108499500968663552476108789878726503588656182201310141680295363288276681975494245221962403791577200693646488548166600714298463119998975 rfl
  have hInt17 : (2505208357807809138751368392669210492027182084782552148037870239762798937687707751791907908302421293313393442082619453328687706896854892481646221553051172240469259041311228701 : Int) * 1099511627776 ≤ (1307667394825 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 537917614205926799186416265949512321209300657127743528480021886579983371482819419885182994270039029763307304554109411449209342183485673229123261015215289399285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G017082P00AtanPositive.hi) = N3.frac (1307667394825) 1099511627776 := root129_rup_cert (1307667394825 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P00AtanValue.lo = N3.frac (1307667394823) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082P00AtanValue.hi = N3.frac (1307667394825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1307667394823 : Int) * 1099511627776 = (1307667394823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P00AtanPositive.lo) = q11EdgeS004G017082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1307667394825 : Int) * 1099511627776 = (1307667394825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P00AtanPositive.hi) = q11EdgeS004G017082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P00 : EV := ⟨⟨((170434878109 : Rat) / 549755813888), ((170434878111 : Rat) / 549755813888)⟩, ⟨((189776882467 : Rat) / 274877906944), ((759107529869 : Rat) / 1099511627776)⟩, ⟨((1307667394823 : Rat) / 1099511627776), ((1307667394825 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082P00AtU_exact : edge q11EdgeS004G017082P00U q11EdgeS004G017082Y = q11EdgeS004G017082P00 := by
  refine q11Edge082_exact q11EdgeS004G017082P00U q11EdgeS004G017082Y q11EdgeS004G017082P00LogArgument q11EdgeS004G017082P00AtanArgument q11EdgeS004G017082P00LogValue q11EdgeS004G017082P00AtanValue q11EdgeS004G017082P00
    q11EdgeS004G017082P00LogArgument_exact q11EdgeS004G017082P00AtanArgument_exact q11EdgeS004G017082P00LogValue_exact q11EdgeS004G017082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P00U = N3.frac (656918046626371591311) (354871197835153445000) := rfl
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
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (656918046626371591311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656918046626371591311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P00LogValue.lo = N3.frac (189776882467) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G017082P00LogValue.hi = N3.frac (759107529869) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (189776882467 : Int) * (274877906944 : Int) = (189776882467 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.lo) = N3.frac (189776882467) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (759107529869 : Int) * (1099511627776 : Int) = (759107529869 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.hi) = N3.frac (759107529869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P00AtanValue.lo = N3.frac (1307667394823) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082P00AtanValue.hi = N3.frac (1307667394825) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((189776882467 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-85101024477 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.lo) - (1 : Rat)) = N3.frac (-85101024477) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (97546252095637122906671022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (656918046626371591311 : Int) * (-85101024477 : Int) * (97546252095637122906671022080000 : Int) = (-55904398765333876065854851519347 : Int) * 354871197835153445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.lo) - (1 : Rat))) = N3.frac (-55904398765333876065854851519347) (97546252095637122906671022080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1307667394823 : Int) * (2438656302390928072666775552 : Int) = (2153640335977446175203984375 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P00AtanValue.lo) = N3.frac (2153640335977446175203984375) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (97546252095637122906671022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (97546252095637122906671022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-55904398765333876065854851519347 : Int) * 2438656302390928072666775552 + (2153640335977446175203984375 : Int) * 97546252095637122906671022080000) * (97546252095637122906671022080000 : Int) = (30241214673763970942304523480653 : Int) * 97546252095637122906671022080000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P00AtanValue.lo)) = N3.frac (30241214673763970942304523480653) (97546252095637122906671022080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((759107529869 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-340404097907 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.hi) - (1 : Rat)) = N3.frac (-340404097907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (656918046626371591311 : Int) * (-340404097907 : Int) * (390185008382548491626684088320000 : Int) = (-223617595060678586216793034486077 : Int) * 354871197835153445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.hi) - (1 : Rat))) = N3.frac (-223617595060678586216793034486077) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1307667394825 : Int) * (2438656302390928072666775552 : Int) = (2153640335980740040822265625 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P00AtanValue.hi) = N3.frac (2153640335980740040822265625) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-223617595060678586216793034486077 : Int) * 2438656302390928072666775552 + (2153640335980740040822265625 : Int) * 390185008382548491626684088320000) * (390185008382548491626684088320000 : Int) = (120964858696239820314769465513923 : Int) * 390185008382548491626684088320000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P00AtanValue.hi)) = N3.frac (120964858696239820314769465513923) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (97546252095637122906671022080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (340869756218 : Int) * 97546252095637122906671022080000 ≤ (30241214673763970942304523480653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54282785006956330566297979977728 rfl
  have hInt80 : (30241214673763970942304523480653 : Int) * 1099511627776 < ((340869756218 : Int)+1) * 97546252095637122906671022080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43263467088680792340373042102271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P00AtanValue.lo))) = N3.frac (340869756218) 1099511627776 := root129_rdn_cert (340869756218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (390185008382548491626684088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((340869756222 : Int)-1) * 390185008382548491626684088320000 < (120964858696239820314769465513923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348328113262862797176940682805247 rfl
  have hInt84 : (120964858696239820314769465513923 : Int) * 1099511627776 ≤ (340869756222 : Int) * 390185008382548491626684088320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41856895119685694449743405514752 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P00AtanValue.hi))) = N3.frac (340869756222) 1099511627776 := root129_rup_cert (340869756222 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P00.g.lo = N3.frac (170434878109) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (340869756218 : Int) * 549755813888 = (170434878109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P00AtanValue.lo))) = q11EdgeS004G017082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P00.g.hi = N3.frac (170434878111) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (340869756222 : Int) * 549755813888 = (170434878111 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P00AtanValue.hi))) = q11EdgeS004G017082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P00.l.lo = N3.frac (189776882467) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (189776882467 : Int) * 274877906944 = (189776882467 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.lo) = q11EdgeS004G017082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P00.l.hi = N3.frac (759107529869) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (759107529869 : Int) * 1099511627776 = (759107529869 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P00LogValue.hi) = q11EdgeS004G017082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P00.a.lo = N3.frac (1307667394823) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1307667394823 : Int) * 1099511627776 = (1307667394823 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082P00AtanValue.lo = q11EdgeS004G017082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P00.a.hi = N3.frac (1307667394825) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1307667394825 : Int) * 1099511627776 = (1307667394825 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082P00AtanValue.hi = q11EdgeS004G017082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P00_exact : edge (q11EdgeS004G017082X - pinnedEdge 0) q11EdgeS004G017082Y = q11EdgeS004G017082P00 := by
  rw [q11EdgeS004G017082P00U_exact]
  exact q11EdgeS004G017082P00AtU_exact

end Li2Lean.P0.Q11Data
end
