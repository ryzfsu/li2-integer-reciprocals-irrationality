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
def q11EdgeS004G017082F03U : Rat := ((1987685038508197010061 : Rat) / 354871197835153445000)
def q11EdgeS004G017082F03LogArgument : Rat := ((4020328936861622687306340785670940135223721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082F03AtanArgument : Rat := ((662561679502732336687 : Rat) / 87836416487500000000)
theorem q11EdgeS004G017082F03U_exact : q11EdgeS004G017082X + frequencyEdge 3 = q11EdgeS004G017082F03U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 2 + (7 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (1987685038508197010061 : Int) * 354871197835153445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G017082X + frequencyEdge 3) = N3.frac (1987685038508197010061) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082F03U = N3.frac (1987685038508197010061) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1987685038508197010061 : Int) * 354871197835153445000 = (1987685038508197010061 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X + frequencyEdge 3) = q11EdgeS004G017082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082F03LogArgument_exact : q11EdgeS004G017082F03U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082F03LogArgument := by
  have hBridge1 : q11EdgeS004G017082F03U = N3.frac (1987685038508197010061) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987685038508197010061 : Int) * (1987685038508197010061 : Int) * (125933567052956615109128606695368025000000 : Int) = (3950891812309332630767434535670940135223721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082F03U * q11EdgeS004G017082F03U) = N3.frac (3950891812309332630767434535670940135223721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03U ^ 2) = (q11EdgeS004G017082F03U * q11EdgeS004G017082F03U) := pow_two q11EdgeS004G017082F03U
  have hBridge8 : (q11EdgeS004G017082F03U ^ 2) = N3.frac (3950891812309332630767434535670940135223721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3950891812309332630767434535670940135223721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (4020328936861622687306340785670940135223721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082F03U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (4020328936861622687306340785670940135223721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082F03LogArgument = N3.frac (4020328936861622687306340785670940135223721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4020328936861622687306340785670940135223721 : Int) * 125933567052956615109128606695368025000000 = (4020328936861622687306340785670940135223721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082F03U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082F03AtanArgument_exact : q11EdgeS004G017082F03U / q11EdgeS004G017082Y = q11EdgeS004G017082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G017082F03U = N3.frac (1987685038508197010061) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1987685038508197010061 : Int) * 70974239567030689 * (87836416487500000000 : Int) = (662561679502732336687 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082F03U / q11EdgeS004G017082Y) = N3.frac (662561679502732336687) (87836416487500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082F03AtanArgument = N3.frac (662561679502732336687) (87836416487500000000) := rfl
  have hInt10 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (662561679502732336687 : Int) * 87836416487500000000 = (662561679502732336687 : Int) * 87836416487500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082F03U / q11EdgeS004G017082Y) = q11EdgeS004G017082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082F03LogK : Int := 5
def q11EdgeS004G017082F03LogDown : Rat := ((1096907311183 : Rat) / 1099511627776)
def q11EdgeS004G017082F03LogUp : Rat := ((68556706949 : Rat) / 68719476736)
def q11EdgeS004G017082F03LogY : Rat := ((-2604316593 : Rat) / 2196418938959)
theorem q11EdgeS004G017082F03LogK_exact : logRed q11EdgeS004G017082F03LogArgument = q11EdgeS004G017082F03LogK := by
  have hBridge1 : q11EdgeS004G017082F03LogArgument = N3.frac (4020328936861622687306340785670940135223721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37679147881745323723180798408573532926681 : Int) * 4020328936861622687306340785670940135223721 + (-1202876819026088215792505438656352978928713 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082F03LogArgument.num = (4020328936861622687306340785670940135223721 : Int) ∧ q11EdgeS004G017082F03LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (37679147881745323723180798408573532926681) (-1202876819026088215792505438656352978928713) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4020328936861622687306340785670940135223721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4020328936861622687306340785670940135223721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4020328936861622687306340785670940135223721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4029874145694611683492115414251776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4020328936861622687306340785670940135223721 : Int) * 1 * (4029874145694611683492115414251776800000000 : Int) = (4020328936861622687306340785670940135223721 : Int) * 125933567052956615109128606695368025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082F03LogArgument / pow2z (5 : Int)) = N3.frac (4020328936861622687306340785670940135223721) (4029874145694611683492115414251776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4029874145694611683492115414251776800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4029874145694611683492115414251776799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4020328936861622687306340785670940135223721 : Int) * 3 ≤ (4 : Int) * 4029874145694611683492115414251776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4058509772193578672049439299994286794328837 rfl
  have hBridge42 : (q11EdgeS004G017082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4029874145694611683492115414251776800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4029874145694611683492115414251776799999999 rfl
  have hInt45 : (2 : Int) * 4029874145694611683492115414251776800000000 ≤ (4020328936861622687306340785670940135223721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4001238519195644694934791528509266805671163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G017082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4020328936861622687306340785670940135223721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G017082F03LogDown_exact : rdn (q11EdgeS004G017082F03LogArgument / pow2z q11EdgeS004G017082F03LogK) = q11EdgeS004G017082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogArgument = N3.frac (4020328936861622687306340785670940135223721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4029874145694611683492115414251776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4020328936861622687306340785670940135223721 : Int) * 1 * (4029874145694611683492115414251776800000000 : Int) = (4020328936861622687306340785670940135223721 : Int) * 125933567052956615109128606695368025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F03LogArgument / pow2z q11EdgeS004G017082F03LogK) = N3.frac (4020328936861622687306340785670940135223721) (4029874145694611683492115414251776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4029874145694611683492115414251776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1096907311183 : Int) * 4029874145694611683492115414251776800000000 ≤ (4020328936861622687306340785670940135223721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3912592194292863191609436911823076237674496 rfl
  have hInt18 : (4020328936861622687306340785670940135223721 : Int) * 1099511627776 < ((1096907311183 : Int)+1) * 4029874145694611683492115414251776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117281951401748491882678502428700562325503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082F03LogArgument / pow2z q11EdgeS004G017082F03LogK)) = N3.frac (1096907311183) 1099511627776 := root129_rdn_cert (1096907311183 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F03LogDown = N3.frac (1096907311183) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1096907311183 : Int) * 1099511627776 = (1096907311183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082F03LogArgument / pow2z q11EdgeS004G017082F03LogK)) = q11EdgeS004G017082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F03LogUp_exact : rup (q11EdgeS004G017082F03LogArgument / pow2z q11EdgeS004G017082F03LogK) = q11EdgeS004G017082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogArgument = N3.frac (4020328936861622687306340785670940135223721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4029874145694611683492115414251776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4020328936861622687306340785670940135223721 : Int) * 1 * (4029874145694611683492115414251776800000000 : Int) = (4020328936861622687306340785670940135223721 : Int) * 125933567052956615109128606695368025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F03LogArgument / pow2z q11EdgeS004G017082F03LogK) = N3.frac (4020328936861622687306340785670940135223721) (4029874145694611683492115414251776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4029874145694611683492115414251776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1096907311184 : Int)-1) * 4029874145694611683492115414251776800000000 < (4020328936861622687306340785670940135223721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3912592194292863191609436911823076237674495 rfl
  have hInt18 : (4020328936861622687306340785670940135223721 : Int) * 1099511627776 ≤ (1096907311184 : Int) * 4029874145694611683492115414251776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117281951401748491882678502428700562325504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082F03LogArgument / pow2z q11EdgeS004G017082F03LogK)) = N3.frac (1096907311184) 1099511627776 := root129_rup_cert (1096907311184 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F03LogUp = N3.frac (68556706949) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1096907311184 : Int) * 68719476736 = (68556706949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082F03LogArgument / pow2z q11EdgeS004G017082F03LogK)) = q11EdgeS004G017082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F03LogY_exact : logCoordinate q11EdgeS004G017082F03LogDown = q11EdgeS004G017082F03LogY := by
  have hBridge1 : q11EdgeS004G017082F03LogDown = N3.frac (1096907311183) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1096907311183 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2604316593 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082F03LogDown - (1 : Rat)) = N3.frac (-2604316593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1096907311183 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2196418938959 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082F03LogDown + (1 : Rat)) = N3.frac (2196418938959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2604316593 : Int) * 1099511627776 * (2196418938959 : Int) = (-2604316593 : Int) * 1099511627776 * (2196418938959 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082F03LogDown - (1 : Rat)) / (q11EdgeS004G017082F03LogDown + (1 : Rat))) = N3.frac (-2604316593) (2196418938959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082F03LogDown = ((q11EdgeS004G017082F03LogDown - (1 : Rat)) / (q11EdgeS004G017082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082F03LogDown = N3.frac (-2604316593) (2196418938959) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt23 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2604316593 : Int) * 2196418938959 = (-2604316593 : Int) * 2196418938959 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082F03LogDown = q11EdgeS004G017082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082F03LogH0 : Rat := ((143719166968543477802002216845911793080927232486618316792324211389882254040921369445876995790812207185898599393371529649438996 : Rat) / 143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055)
def q11EdgeS004G017082F03LogH1 : Rat := ((29790959729366615184634126331279043562843118724575412788010889610625111983876181879968373262736280727 : Rat) / 89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965)
def q11EdgeS004G017082F03LogH2 : Rat := ((1235049033728675187728534589198263111979068255347627630758571871850356233376 : Rat) / 6175238967333919110134139346102483332468581428469001247746679639366136863255)
def q11EdgeS004G017082F03LogH3 : Rat := ((36572600275003977290019167769571836775230632281105 : Rat) / 256007921983949667402442834395569316272779525047371)
def q11EdgeS004G017082F03LogH4 : Rat := ((53066878751779822224189332 : Rat) / 477601359386360157432364419)
def q11EdgeS004G017082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F03LogP1 : Rat := ((6782464916575127649 : Rat) / 4824256155417779368003681)
def q11EdgeS004G017082F03LogP2 : Rat := ((46001830344572453259458896780644267201 : Rat) / 23273447453086333400222075854142665115707229549761)
def q11EdgeS004G017082F03LogP3 : Rat := ((312005800410303779788100627512060072484897626216638940449 : Rat) / 112277072133343983820620715383681515135792389608527295413575993443020670241)
def q11EdgeS004G017082F03LogP4 : Rat := ((2116168395050826953779323668623475840589670918301044188806412105786284374401 : Rat) / 541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121)
def q11EdgeS004G017082F03LogP5 : Rat := ((14352837896997328804729101730080068989118526481768970745671320641886498273899796044010682913249 : Rat) / 2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401)
def q11EdgeS004G017082F03LogP6 : Rat := ((97347619489674318279969525243206798149458774287684502417750120627089498164313277845168596548683378666865368321601 : Rat) / 12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081)
theorem q11EdgeS004G017082F03LogH6_exact : hsum (q11EdgeS004G017082F03LogY ^ 2) 6 0 = q11EdgeS004G017082F03LogH6 := by
  have hBridge1 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt2 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge6 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge8 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082F03LogH5_exact : hsum (q11EdgeS004G017082F03LogY ^ 2) 5 1 = q11EdgeS004G017082F03LogH5 := by
  have hBridge1 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt2 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge6 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge8 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6782464916575127649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4824256155417779368003681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH6)) = q11EdgeS004G017082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 5 0 q11EdgeS004G017082F03LogH6 q11EdgeS004G017082F03LogH5 q11EdgeS004G017082F03LogH6_exact hBridge32
theorem q11EdgeS004G017082F03LogH4_exact : hsum (q11EdgeS004G017082F03LogY ^ 2) 4 2 = q11EdgeS004G017082F03LogH4 := by
  have hBridge1 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt2 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge6 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge8 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogH4 = N3.frac (53066878751779822224189332) (477601359386360157432364419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53066817709595573048040491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6782464916575127649 : Int) * (1 : Int) * (53066817709595573048040491 : Int) = (6782464916575127649 : Int) * 4824256155417779368003681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH5) = N3.frac (6782464916575127649) (53066817709595573048040491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53066817709595573048040491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (477601359386360157432364419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53066817709595573048040491 + (6782464916575127649 : Int) * 9) * (477601359386360157432364419 : Int) = (53066878751779822224189332 : Int) * 9 * 53066817709595573048040491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH5)) = N3.frac (53066878751779822224189332) (477601359386360157432364419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (477601359386360157432364419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (477601359386360157432364419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53066878751779822224189332 : Int) * 477601359386360157432364419 = (53066878751779822224189332 : Int) * 477601359386360157432364419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH5)) = q11EdgeS004G017082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 4 1 q11EdgeS004G017082F03LogH5 q11EdgeS004G017082F03LogH4 q11EdgeS004G017082F03LogH5_exact hBridge32
theorem q11EdgeS004G017082F03LogH3_exact : hsum (q11EdgeS004G017082F03LogY ^ 2) 3 3 = q11EdgeS004G017082F03LogH3 := by
  have hBridge1 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt2 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge6 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge8 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogH3 = N3.frac (36572600275003977290019167769571836775230632281105) (256007921983949667402442834395569316272779525047371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F03LogH4 = N3.frac (53066878751779822224189332) (477601359386360157432364419) := rfl
  have hInt19 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (477601359386360157432364419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256007921983949667402442834395569316272779525047371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6782464916575127649 : Int) * (53066878751779822224189332 : Int) * (256007921983949667402442834395569316272779525047371 : Int) = (39991582596232527334284490505879119271560052 : Int) * 4824256155417779368003681 * 477601359386360157432364419 := rfl
  have hBridge23 : ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH4) = N3.frac (39991582596232527334284490505879119271560052) (256007921983949667402442834395569316272779525047371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256007921983949667402442834395569316272779525047371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256007921983949667402442834395569316272779525047371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256007921983949667402442834395569316272779525047371 + (39991582596232527334284490505879119271560052 : Int) * 7) * (256007921983949667402442834395569316272779525047371 : Int) = (36572600275003977290019167769571836775230632281105 : Int) * 7 * 256007921983949667402442834395569316272779525047371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH4)) = N3.frac (36572600275003977290019167769571836775230632281105) (256007921983949667402442834395569316272779525047371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256007921983949667402442834395569316272779525047371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256007921983949667402442834395569316272779525047371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36572600275003977290019167769571836775230632281105 : Int) * 256007921983949667402442834395569316272779525047371 = (36572600275003977290019167769571836775230632281105 : Int) * 256007921983949667402442834395569316272779525047371 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH4)) = q11EdgeS004G017082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 3 2 q11EdgeS004G017082F03LogH4 q11EdgeS004G017082F03LogH3 q11EdgeS004G017082F03LogH4_exact hBridge32
theorem q11EdgeS004G017082F03LogH2_exact : hsum (q11EdgeS004G017082F03LogY ^ 2) 2 4 = q11EdgeS004G017082F03LogH2 := by
  have hBridge1 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt2 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge6 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge8 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogH2 = N3.frac (1235049033728675187728534589198263111979068255347627630758571871850356233376) (6175238967333919110134139346102483332468581428469001247746679639366136863255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F03LogH3 = N3.frac (36572600275003977290019167769571836775230632281105) (256007921983949667402442834395569316272779525047371) := rfl
  have hInt19 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (256007921983949667402442834395569316272779525047371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1235047793466783822026827869220496666493716285693800249549335927873227372651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6782464916575127649 : Int) * (36572600275003977290019167769571836775230632281105 : Int) * (1235047793466783822026827869220496666493716285693800249549335927873227372651 : Int) = (248052378273140341343995553289097070393930765476241847188795425772145 : Int) * 4824256155417779368003681 * 256007921983949667402442834395569316272779525047371 := rfl
  have hBridge23 : ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH3) = N3.frac (248052378273140341343995553289097070393930765476241847188795425772145) (1235047793466783822026827869220496666493716285693800249549335927873227372651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1235047793466783822026827869220496666493716285693800249549335927873227372651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6175238967333919110134139346102483332468581428469001247746679639366136863255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1235047793466783822026827869220496666493716285693800249549335927873227372651 + (248052378273140341343995553289097070393930765476241847188795425772145 : Int) * 5) * (6175238967333919110134139346102483332468581428469001247746679639366136863255 : Int) = (1235049033728675187728534589198263111979068255347627630758571871850356233376 : Int) * 5 * 1235047793466783822026827869220496666493716285693800249549335927873227372651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH3)) = N3.frac (1235049033728675187728534589198263111979068255347627630758571871850356233376) (6175238967333919110134139346102483332468581428469001247746679639366136863255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6175238967333919110134139346102483332468581428469001247746679639366136863255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6175238967333919110134139346102483332468581428469001247746679639366136863255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1235049033728675187728534589198263111979068255347627630758571871850356233376 : Int) * 6175238967333919110134139346102483332468581428469001247746679639366136863255 = (1235049033728675187728534589198263111979068255347627630758571871850356233376 : Int) * 6175238967333919110134139346102483332468581428469001247746679639366136863255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH3)) = q11EdgeS004G017082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 2 3 q11EdgeS004G017082F03LogH3 q11EdgeS004G017082F03LogH2 q11EdgeS004G017082F03LogH3_exact hBridge32
theorem q11EdgeS004G017082F03LogH1_exact : hsum (q11EdgeS004G017082F03LogY ^ 2) 1 5 = q11EdgeS004G017082F03LogH1 := by
  have hBridge1 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt2 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge6 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge8 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogH1 = N3.frac (29790959729366615184634126331279043562843118724575412788010889610625111983876181879968373262736280727) (89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F03LogH2 = N3.frac (1235049033728675187728534589198263111979068255347627630758571871850356233376) (6175238967333919110134139346102483332468581428469001247746679639366136863255) := rfl
  have hInt19 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6175238967333919110134139346102483332468581428469001247746679639366136863255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29790934599336390640381213041496299764929497817212532566333732528138279698556135191609683072633641655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6782464916575127649 : Int) * (1235049033728675187728534589198263111979068255347627630758571871850356233376 : Int) * (29790934599336390640381213041496299764929497817212532566333732528138279698556135191609683072633641655 : Int) = (8376676741514750971096594247932637873635787626740559052360828944095106682229452896730034213024 : Int) * 4824256155417779368003681 * 6175238967333919110134139346102483332468581428469001247746679639366136863255 := rfl
  have hBridge23 : ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH2) = N3.frac (8376676741514750971096594247932637873635787626740559052360828944095106682229452896730034213024) (29790934599336390640381213041496299764929497817212532566333732528138279698556135191609683072633641655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29790934599336390640381213041496299764929497817212532566333732528138279698556135191609683072633641655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29790934599336390640381213041496299764929497817212532566333732528138279698556135191609683072633641655 + (8376676741514750971096594247932637873635787626740559052360828944095106682229452896730034213024 : Int) * 3) * (89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965 : Int) = (29790959729366615184634126331279043562843118724575412788010889610625111983876181879968373262736280727 : Int) * 3 * 29790934599336390640381213041496299764929497817212532566333732528138279698556135191609683072633641655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH2)) = N3.frac (29790959729366615184634126331279043562843118724575412788010889610625111983876181879968373262736280727) (89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29790959729366615184634126331279043562843118724575412788010889610625111983876181879968373262736280727 : Int) * 89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965 = (29790959729366615184634126331279043562843118724575412788010889610625111983876181879968373262736280727 : Int) * 89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH2)) = q11EdgeS004G017082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 1 4 q11EdgeS004G017082F03LogH2 q11EdgeS004G017082F03LogH1 q11EdgeS004G017082F03LogH2_exact hBridge32
theorem q11EdgeS004G017082F03LogH0_exact : hsum (q11EdgeS004G017082F03LogY ^ 2) 0 6 = q11EdgeS004G017082F03LogH0 := by
  have hBridge1 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt2 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge6 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge8 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F03LogH0 = N3.frac (143719166968543477802002216845911793080927232486618316792324211389882254040921369445876995790812207185898599393371529649438996) (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F03LogH1 = N3.frac (29790959729366615184634126331279043562843118724575412788010889610625111983876181879968373262736280727) (89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965) := rfl
  have hInt19 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6782464916575127649 : Int) * (29790959729366615184634126331279043562843118724575412788010889610625111983876181879968373262736280727 : Int) * (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 : Int) = (67352046398510509007352707262812744124365535149573983619598179963328987062456235788189616411941294966718816791174506941 : Int) * 4824256155417779368003681 * 89372803798009171921143639124488899294788493451637597699001197584414839095668405574829049217900924965 := rfl
  have hBridge23 : ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH1) = N3.frac (67352046398510509007352707262812744124365535149573983619598179963328987062456235788189616411941294966718816791174506941) (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 + (67352046398510509007352707262812744124365535149573983619598179963328987062456235788189616411941294966718816791174506941 : Int) * 1) * (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 : Int) = (143719166968543477802002216845911793080927232486618316792324211389882254040921369445876995790812207185898599393371529649438996 : Int) * 1 * 143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH1)) = N3.frac (143719166968543477802002216845911793080927232486618316792324211389882254040921369445876995790812207185898599393371529649438996) (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143719166968543477802002216845911793080927232486618316792324211389882254040921369445876995790812207185898599393371529649438996 : Int) * 143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 = (143719166968543477802002216845911793080927232486618316792324211389882254040921369445876995790812207185898599393371529649438996 : Int) * 143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F03LogY ^ 2) * q11EdgeS004G017082F03LogH1)) = q11EdgeS004G017082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 0 5 q11EdgeS004G017082F03LogH1 q11EdgeS004G017082F03LogH0 q11EdgeS004G017082F03LogH1_exact hBridge32
theorem q11EdgeS004G017082F03LogP0_exact : (q11EdgeS004G017082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F03LogP0 := by
  have hBridge1 : q11EdgeS004G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082F03LogP1_exact : (q11EdgeS004G017082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F03LogP1 := by
  have hBridge1 : q11EdgeS004G017082F03LogP1 = N3.frac (6782464916575127649) (4824256155417779368003681) := rfl
  have hBridge2 : q11EdgeS004G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt4 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge8 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge10 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6782464916575127649 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 1 * 4824256155417779368003681 := rfl
  have hBridge15 : (q11EdgeS004G017082F03LogP0 * (q11EdgeS004G017082F03LogY ^ 2)) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6782464916575127649 : Int) * 4824256155417779368003681 = (6782464916575127649 : Int) * 4824256155417779368003681 := rfl
  have hBridge19 : (q11EdgeS004G017082F03LogP0 * (q11EdgeS004G017082F03LogY ^ 2)) = q11EdgeS004G017082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 0 q11EdgeS004G017082F03LogP0 q11EdgeS004G017082F03LogP1 q11EdgeS004G017082F03LogP0_exact hBridge19
theorem q11EdgeS004G017082F03LogP2_exact : (q11EdgeS004G017082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F03LogP2 := by
  have hBridge1 : q11EdgeS004G017082F03LogP2 = N3.frac (46001830344572453259458896780644267201) (23273447453086333400222075854142665115707229549761) := rfl
  have hBridge2 : q11EdgeS004G017082F03LogP1 = N3.frac (6782464916575127649) (4824256155417779368003681) := rfl
  have hBridge3 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt4 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge8 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge10 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge9.trans hBridge8
  have hInt11 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23273447453086333400222075854142665115707229549761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6782464916575127649 : Int) * (6782464916575127649 : Int) * (23273447453086333400222075854142665115707229549761 : Int) = (46001830344572453259458896780644267201 : Int) * 4824256155417779368003681 * 4824256155417779368003681 := rfl
  have hBridge15 : (q11EdgeS004G017082F03LogP1 * (q11EdgeS004G017082F03LogY ^ 2)) = N3.frac (46001830344572453259458896780644267201) (23273447453086333400222075854142665115707229549761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23273447453086333400222075854142665115707229549761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23273447453086333400222075854142665115707229549761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46001830344572453259458896780644267201 : Int) * 23273447453086333400222075854142665115707229549761 = (46001830344572453259458896780644267201 : Int) * 23273447453086333400222075854142665115707229549761 := rfl
  have hBridge19 : (q11EdgeS004G017082F03LogP1 * (q11EdgeS004G017082F03LogY ^ 2)) = q11EdgeS004G017082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 1 q11EdgeS004G017082F03LogP1 q11EdgeS004G017082F03LogP2 q11EdgeS004G017082F03LogP1_exact hBridge19
theorem q11EdgeS004G017082F03LogP3_exact : (q11EdgeS004G017082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F03LogP3 := by
  have hBridge1 : q11EdgeS004G017082F03LogP3 = N3.frac (312005800410303779788100627512060072484897626216638940449) (112277072133343983820620715383681515135792389608527295413575993443020670241) := rfl
  have hBridge2 : q11EdgeS004G017082F03LogP2 = N3.frac (46001830344572453259458896780644267201) (23273447453086333400222075854142665115707229549761) := rfl
  have hBridge3 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt4 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge8 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge10 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge9.trans hBridge8
  have hInt11 : (23273447453086333400222075854142665115707229549761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112277072133343983820620715383681515135792389608527295413575993443020670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46001830344572453259458896780644267201 : Int) * (6782464916575127649 : Int) * (112277072133343983820620715383681515135792389608527295413575993443020670241 : Int) = (312005800410303779788100627512060072484897626216638940449 : Int) * 23273447453086333400222075854142665115707229549761 * 4824256155417779368003681 := rfl
  have hBridge15 : (q11EdgeS004G017082F03LogP2 * (q11EdgeS004G017082F03LogY ^ 2)) = N3.frac (312005800410303779788100627512060072484897626216638940449) (112277072133343983820620715383681515135792389608527295413575993443020670241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (112277072133343983820620715383681515135792389608527295413575993443020670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (112277072133343983820620715383681515135792389608527295413575993443020670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312005800410303779788100627512060072484897626216638940449 : Int) * 112277072133343983820620715383681515135792389608527295413575993443020670241 = (312005800410303779788100627512060072484897626216638940449 : Int) * 112277072133343983820620715383681515135792389608527295413575993443020670241 := rfl
  have hBridge19 : (q11EdgeS004G017082F03LogP2 * (q11EdgeS004G017082F03LogY ^ 2)) = q11EdgeS004G017082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 2 q11EdgeS004G017082F03LogP2 q11EdgeS004G017082F03LogP3 q11EdgeS004G017082F03LogP2_exact hBridge19
theorem q11EdgeS004G017082F03LogP4_exact : (q11EdgeS004G017082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F03LogP4 := by
  have hBridge1 : q11EdgeS004G017082F03LogP4 = N3.frac (2116168395050826953779323668623475840589670918301044188806412105786284374401) (541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121) := rfl
  have hBridge2 : q11EdgeS004G017082F03LogP3 = N3.frac (312005800410303779788100627512060072484897626216638940449) (112277072133343983820620715383681515135792389608527295413575993443020670241) := rfl
  have hBridge3 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt4 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge8 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge10 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge9.trans hBridge8
  have hInt11 : (112277072133343983820620715383681515135792389608527295413575993443020670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312005800410303779788100627512060072484897626216638940449 : Int) * (6782464916575127649 : Int) * (541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121 : Int) = (2116168395050826953779323668623475840589670918301044188806412105786284374401 : Int) * 112277072133343983820620715383681515135792389608527295413575993443020670241 * 4824256155417779368003681 := rfl
  have hBridge15 : (q11EdgeS004G017082F03LogP3 * (q11EdgeS004G017082F03LogY ^ 2)) = N3.frac (2116168395050826953779323668623475840589670918301044188806412105786284374401) (541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2116168395050826953779323668623475840589670918301044188806412105786284374401 : Int) * 541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121 = (2116168395050826953779323668623475840589670918301044188806412105786284374401 : Int) * 541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121 := rfl
  have hBridge19 : (q11EdgeS004G017082F03LogP3 * (q11EdgeS004G017082F03LogY ^ 2)) = q11EdgeS004G017082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 3 q11EdgeS004G017082F03LogP3 q11EdgeS004G017082F03LogP4 q11EdgeS004G017082F03LogP3_exact hBridge19
theorem q11EdgeS004G017082F03LogP5_exact : (q11EdgeS004G017082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F03LogP5 := by
  have hBridge1 : q11EdgeS004G017082F03LogP5 = N3.frac (14352837896997328804729101730080068989118526481768970745671320641886498273899796044010682913249) (2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401) := rfl
  have hBridge2 : q11EdgeS004G017082F03LogP4 = N3.frac (2116168395050826953779323668623475840589670918301044188806412105786284374401) (541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121) := rfl
  have hBridge3 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt4 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge8 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge10 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge9.trans hBridge8
  have hInt11 : (541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2116168395050826953779323668623475840589670918301044188806412105786284374401 : Int) * (6782464916575127649 : Int) * (2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401 : Int) = (14352837896997328804729101730080068989118526481768970745671320641886498273899796044010682913249 : Int) * 541653356351570738916022055299932722998718142131136955751522409602514176337384276211085146775157121 * 4824256155417779368003681 := rfl
  have hBridge15 : (q11EdgeS004G017082F03LogP4 * (q11EdgeS004G017082F03LogY ^ 2)) = N3.frac (14352837896997328804729101730080068989118526481768970745671320641886498273899796044010682913249) (2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14352837896997328804729101730080068989118526481768970745671320641886498273899796044010682913249 : Int) * 2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401 = (14352837896997328804729101730080068989118526481768970745671320641886498273899796044010682913249 : Int) * 2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401 := rfl
  have hBridge19 : (q11EdgeS004G017082F03LogP4 * (q11EdgeS004G017082F03LogY ^ 2)) = q11EdgeS004G017082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 4 q11EdgeS004G017082F03LogP4 q11EdgeS004G017082F03LogP5 q11EdgeS004G017082F03LogP4_exact hBridge19
theorem q11EdgeS004G017082F03LogP6_exact : (q11EdgeS004G017082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F03LogP6 := by
  have hBridge1 : q11EdgeS004G017082F03LogP6 = N3.frac (97347619489674318279969525243206798149458774287684502417750120627089498164313277845168596548683378666865368321601) (12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081) := rfl
  have hBridge2 : q11EdgeS004G017082F03LogP5 = N3.frac (14352837896997328804729101730080068989118526481768970745671320641886498273899796044010682913249) (2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401) := rfl
  have hBridge3 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hInt4 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge8 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge10 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge9.trans hBridge8
  have hInt11 : (2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14352837896997328804729101730080068989118526481768970745671320641886498273899796044010682913249 : Int) * (6782464916575127649 : Int) * (12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081 : Int) = (97347619489674318279969525243206798149458774287684502417750120627089498164313277845168596548683378666865368321601 : Int) * 2613074538481765078027149263512809641239692874928784858515283487121859831126078308902567410930832640810975139537358881362401 * 4824256155417779368003681 := rfl
  have hBridge15 : (q11EdgeS004G017082F03LogP5 * (q11EdgeS004G017082F03LogY ^ 2)) = N3.frac (97347619489674318279969525243206798149458774287684502417750120627089498164313277845168596548683378666865368321601) (12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97347619489674318279969525243206798149458774287684502417750120627089498164313277845168596548683378666865368321601 : Int) * 12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081 = (97347619489674318279969525243206798149458774287684502417750120627089498164313277845168596548683378666865368321601 : Int) * 12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081 := rfl
  have hBridge19 : (q11EdgeS004G017082F03LogP5 * (q11EdgeS004G017082F03LogY ^ 2)) = q11EdgeS004G017082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03LogY ^ 2) 5 q11EdgeS004G017082F03LogP5 q11EdgeS004G017082F03LogP6 q11EdgeS004G017082F03LogP5_exact hBridge19
def q11EdgeS004G017082F03LogPositive : QI := ⟨((3808009518149 : Rat) / 1099511627776), ((3808009518151 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082F03LogPositive_exact : logPos q11EdgeS004G017082F03LogArgument q11EdgeS004G017082F03LogK = q11EdgeS004G017082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082F03LogArgument q11EdgeS004G017082F03LogK q11EdgeS004G017082F03LogDown q11EdgeS004G017082F03LogUp q11EdgeS004G017082F03LogY q11EdgeS004G017082F03LogH0 q11EdgeS004G017082F03LogP6 q11EdgeS004G017082F03LogPositive
    q11EdgeS004G017082F03LogDown_exact q11EdgeS004G017082F03LogUp_exact q11EdgeS004G017082F03LogY_exact q11EdgeS004G017082F03LogH0_exact q11EdgeS004G017082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F03LogDown = N3.frac (1096907311183) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082F03LogUp = N3.frac (68556706949) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G017082F03LogY = N3.frac (-2604316593) (2196418938959) := rfl
  have hBridge7 : q11EdgeS004G017082F03LogH0 = N3.frac (143719166968543477802002216845911793080927232486618316792324211389882254040921369445876995790812207185898599393371529649438996) (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055) := rfl
  have hBridge8 : q11EdgeS004G017082F03LogP6 = N3.frac (97347619489674318279969525243206798149458774287684502417750120627089498164313277845168596548683378666865368321601) (12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1096907311183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096907311182 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2196418938959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2196418938958 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2604316593 : Int) * 1 < (0 : Int) * 2196418938959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2604316592 rfl
  have hBridge16 : q11EdgeS004G017082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082F03LogY) = N3.frac (2604316593) (2196418938959) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2604316593) (2196418938959))
  have hInt18 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2604316593 : Int) * (143719166968543477802002216845911793080927232486618316792324211389882254040921369445876995790812207185898599393371529649438996 : Int) * (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 : Int) = (-374290211268315288281681541954592206935041383390468732879980478758309946515012823456180675575003388121189558015617208879825450424060628 : Int) * 2196418938959 * 143719099616497079291493209493204530268183108121083167218340591791702290711934306989641207601195795244603632674554738474932055 := rfl
  have hBridge22 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0) = N3.frac (-374290211268315288281681541954592206935041383390468732879980478758309946515012823456180675575003388121189558015617208879825450424060628) (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-374290211268315288281681541954592206935041383390468732879980478758309946515012823456180675575003388121189558015617208879825450424060628 : Int) * (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 : Int) = (-748580422536630576563363083909184413870082766780937465759960957516619893030025646912361351150006776242379116031234417759650900848121256 : Int) * 1 * 315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) = N3.frac (-748580422536630576563363083909184413870082766780937465759960957516619893030025646912361351150006776242379116031234417759650900848121256) (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27688366678889033466821065341921014354148885149636236933869210648355545672321939251517069206037773486750209108219169850950317446262911032152161829147249673137679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2604316593 : Int) * (97347619489674318279969525243206798149458774287684502417750120627089498164313277845168596548683378666865368321601 : Int) * (27688366678889033466821065341921014354148885149636236933869210648355545672321939251517069206037773486750209108219169850950317446262911032152161829147249673137679 : Int) = (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393 : Int) * 2196418938959 * 12606140926836128162169952312804193316498195190445251818454414616988592936012045360483737417735682127478400911496504032066932615161562886784862998081 := rfl
  have hBridge32 : ((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) = N3.frac (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393) (27688366678889033466821065341921014354148885149636236933869210648355545672321939251517069206037773486750209108219169850950317446262911032152161829147249673137679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2196418938959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2604316593 : Int) * (-2604316593 : Int) * (4824256155417779368003681 : Int) = (6782464916575127649 : Int) * 2196418938959 * 2196418938959 := rfl
  have hBridge37 : (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) = N3.frac (6782464916575127649) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082F03LogY ^ 2) = (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogY) := pow_two q11EdgeS004G017082F03LogY
  have hBridge39 : (q11EdgeS004G017082F03LogY ^ 2) = N3.frac (6782464916575127649) (4824256155417779368003681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4824256155417779368003681 - (6782464916575127649 : Int) * 1) * (4824256155417779368003681 : Int) = (4824249372952862792876032 : Int) * 1 * 4824256155417779368003681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2)) = N3.frac (4824249372952862792876032) (4824256155417779368003681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27688366678889033466821065341921014354148885149636236933869210648355545672321939251517069206037773486750209108219169850950317446262911032152161829147249673137679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4824256155417779368003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (27688327751566448008126583826612125050712668787033637446428942926670926934857791745706677887118658006866214864067034920082783988377156285944870593484105751461888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4824249372952862792876032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393 : Int) * 4824256155417779368003681 * (27688327751566448008126583826612125050712668787033637446428942926670926934857791745706677887118658006866214864067034920082783988377156285944870593484105751461888 : Int) = (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393 : Int) * 27688366678889033466821065341921014354148885149636236933869210648355545672321939251517069206037773486750209108219169850950317446262911032152161829147249673137679 * (4824249372952862792876032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))) = N3.frac (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393) (27688327751566448008126583826612125050712668787033637446428942926670926934857791745706677887118658006866214864067034920082783988377156285944870593484105751461888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27688327751566448008126583826612125050712668787033637446428942926670926934857791745706677887118658006866214864067034920082783988377156285944870593484105751461888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393 : Int) * (13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944 : Int) = (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393 : Int) * 1 * 27688327751566448008126583826612125050712668787033637446428942926670926934857791745706677887118658006866214864067034920082783988377156285944870593484105751461888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2)))) = N3.frac (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393) (13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G017082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G017082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((68556706949 : Int) * 1099511627776 - (1096907311183 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G017082F03LogUp - q11EdgeS004G017082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1096907311183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1096907311183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1096907311183 : Int) = (1 : Int) * 1099511627776 * (1096907311183 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082F03LogUp - q11EdgeS004G017082F03LogDown) / q11EdgeS004G017082F03LogDown) = N3.frac (1) (1096907311183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-748580422536630576563363083909184413870082766780937465759960957516619893030025646912361351150006776242379116031234417759650900848121256 : Int) * 13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944 - (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393 : Int) * 315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745) * (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) = (-1805669317013564569046188106964605855911984490629106690257416189083945976460904061312909847353184084212770783644762617677032024906132509310148249894356510464711 : Int) * 315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 * 13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) = N3.frac (-1805669317013564569046188106964605855911984490629106690257416189083945976460904061312909847353184084212770783644762617677032024906132509310148249894356510464711) (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1805669317013564569046188106964605855911984490629106690257416189083945976460904061312909847353184084212770783644762617677032024906132509310148249894356510464711 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920) * (14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 : Int) = (50298809033450274658063282784985920361417525969704900975406534275462473950424650475346097603906817499072071750012786997077856183991088018271822188195912012930774526893348202389 : Int) * 761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) + ((q11EdgeS004G017082F03LogK : Rat) * L2.lo)) = N3.frac (50298809033450274658063282784985920361417525969704900975406534275462473950424650475346097603906817499072071750012786997077856183991088018271822188195912012930774526893348202389) (14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-748580422536630576563363083909184413870082766780937465759960957516619893030025646912361351150006776242379116031234417759650900848121256 : Int) * 13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944 + (253524020726009019262487854125215824951037179846858505195495256876880745365364109942391860874258655365419698017002044625393 : Int) * 315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745) * (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) = (-1805669317013564569046188106964605828024342210768114571383752235310205231846814278158474275848705827755888793454710524013927328737680419113981468024131601671481 : Int) * 315667352287809338709744006669817800492414742056036266239502814107810890105916511276698718603521914210764528749562502038875998062717430745 * 13844163875783224004063291913306062525356334393516818723214471463335463467428895872853338943559329003433107432033517460041391994188578142972435296742052875730944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) = N3.frac (-1805669317013564569046188106964605828024342210768114571383752235310205231846814278158474275848705827755888793454710524013927328737680419113981468024131601671481) (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1096907311183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1805669317013564569046188106964605828024342210768114571383752235310205231846814278158474275848705827755888793454710524013927328737680419113981468024131601671481 : Int) * 1096907311183 + (1 : Int) * 761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920) * (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) = (-1805669316319404720346769539672836307292759069190604676625889035111235125021590500285802843124309691693305286533980257320181295808448684187271338391404604925241 : Int) * 761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 * 1096907311183 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) + ((q11EdgeS004G017082F03LogUp - q11EdgeS004G017082F03LogDown) / q11EdgeS004G017082F03LogDown)) = N3.frac (-1805669316319404720346769539672836307292759069190604676625889035111235125021590500285802843124309691693305286533980257320181295808448684187271338391404604925241) (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1805669316319404720346769539672836307292759069190604676625889035111235125021590500285802843124309691693305286533980257320181295808448684187271338391404604925241 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920) * (14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 : Int) = (50298809033463514706519599992954291870010830235635032300329182116194854550406402741532704191465026360567168599580001921628884536211754925136641900070011952178990959590721869931 : Int) * 761429013168077320223481055231833438894598391643425029776795930483450490708589273006933641895763095188820908761843460302276559680371797863483941320812908165201920 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) + ((q11EdgeS004G017082F03LogUp - q11EdgeS004G017082F03LogDown) / q11EdgeS004G017082F03LogDown)) + ((q11EdgeS004G017082F03LogK : Rat) * L2.hi)) = N3.frac (50298809033463514706519599992954291870010830235635032300329182116194854550406402741532704191465026360567168599580001921628884536211754925136641900070011952178990959590721869931) (14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3808009518149 : Int) * 14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 ≤ (50298809033450274658063282784985920361417525969704900975406534275462473950424650475346097603906817499072071750012786997077856183991088018271822188195912012930774526893348202389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1128467253038802797633089060188727984713420454790413256533988329801560812605883233771640131583187678859522056726330688212159857114669269682793210229010267341570355492881956864 rfl
  have hInt115 : (50298809033450274658063282784985920361417525969704900975406534275462473950424650475346097603906817499072071750012786997077856183991088018271822188195912012930774526893348202389 : Int) * 1099511627776 < ((3808009518149 : Int)+1) * 14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13394638619460230562342364416370595114319904581133068298962149870642670043499716608432141795444764423588386511881828573534753283761562836783193829734004491058429644507118043135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) + ((q11EdgeS004G017082F03LogK : Rat) * L2.lo))) = N3.frac (3808009518149) 1099511627776 := root129_rdn_cert (3808009518149 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3808009518151 : Int)-1) * 14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 < (50298809033463514706519599992954291870010830235635032300329182116194854550406402741532704191465026360567168599580001921628884536211754925136641900070011952178990959590721869931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162948610578218801161310920954150292963567170015016352709239606857280048112936647418752658016901686829496304060380951337781831471347354679745947975155128782841954716358803455 rfl
  have hInt119 : (50298809033463514706519599992954291870010830235635032300329182116194854550406402741532704191465026360567168599580001921628884536211754925136641900070011952178990959590721869931 : Int) * 1099511627776 ≤ (3808009518151 : Int) * 14523105872499033359975453476559323099033325035923481555496138200444230856105599842203781927027952102447908568608159261746913140876232106465987039963014758400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13360157261920814558814142555605172806069757865908465202786898593586950807992663194785029269011050415618412264547778310409131309404884751786241091987859629617158045283641196544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) + ((q11EdgeS004G017082F03LogUp - q11EdgeS004G017082F03LogDown) / q11EdgeS004G017082F03LogDown)) + ((q11EdgeS004G017082F03LogK : Rat) * L2.hi))) = N3.frac (3808009518151) 1099511627776 := root129_rup_cert (3808009518151 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082F03LogPositive.lo = N3.frac (3808009518149) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G017082F03LogPositive.hi = N3.frac (3808009518151) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3808009518149 : Int) * 1099511627776 = (3808009518149 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) + ((q11EdgeS004G017082F03LogK : Rat) * L2.lo))) = q11EdgeS004G017082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3808009518151 : Int) * 1099511627776 = (3808009518151 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082F03LogY * q11EdgeS004G017082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F03LogY) * q11EdgeS004G017082F03LogP6) / ((1 : Rat) - (q11EdgeS004G017082F03LogY ^ 2))))) + ((q11EdgeS004G017082F03LogUp - q11EdgeS004G017082F03LogDown) / q11EdgeS004G017082F03LogDown)) + ((q11EdgeS004G017082F03LogK : Rat) * L2.hi))) = q11EdgeS004G017082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082F03LogValue : QI := ⟨((3808009518149 : Rat) / 1099511627776), ((3808009518151 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082F03LogValue_exact : logI q11EdgeS004G017082F03LogArgument = q11EdgeS004G017082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082F03LogArgument q11EdgeS004G017082F03LogK q11EdgeS004G017082F03LogPositive q11EdgeS004G017082F03LogValue q11EdgeS004G017082F03LogK_exact q11EdgeS004G017082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F03LogArgument = N3.frac (4020328936861622687306340785670940135223721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (4020328936861622687306340785670940135223721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4020328936861622687306340785670940135223720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F03LogPositive.lo = N3.frac (3808009518149) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G017082F03LogPositive.hi = N3.frac (3808009518151) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082F03LogValue.lo = N3.frac (3808009518149) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G017082F03LogValue.hi = N3.frac (3808009518151) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3808009518149 : Int) * 1099511627776 = (3808009518149 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G017082F03LogPositive.lo = q11EdgeS004G017082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3808009518151 : Int) * 1099511627776 = (3808009518151 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082F03LogPositive.hi = q11EdgeS004G017082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082F03AtanMagnitude : Rat := ((662561679502732336687 : Rat) / 87836416487500000000)
def q11EdgeS004G017082F03AtanReduced : Rat := ((87836416487500000000 : Rat) / 662561679502732336687)
def q11EdgeS004G017082F03AtanRatio : Rat := ((-311216013552732336687 : Rat) / 2738083134498429346748)
def q11EdgeS004G017082F03AtanDown : Rat := ((-62486346989 : Rat) / 549755813888)
def q11EdgeS004G017082F03AtanUp : Rat := ((-124972693977 : Rat) / 1099511627776)
def q11EdgeS004G017082F03AtanIndex : Nat := 1
theorem q11EdgeS004G017082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082F03AtanArgument = q11EdgeS004G017082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082F03AtanArgument = N3.frac (662561679502732336687) (87836416487500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt5 : (0 : Int) * 87836416487500000000 ≤ (662561679502732336687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 662561679502732336687 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082F03AtanMagnitude = N3.frac (662561679502732336687) (87836416487500000000) := rfl
  have hInt8 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (662561679502732336687 : Int) * 87836416487500000000 = (662561679502732336687 : Int) * 87836416487500000000 := rfl
  have hBridge11 : q11EdgeS004G017082F03AtanArgument = q11EdgeS004G017082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082F03AtanMagnitude = q11EdgeS004G017082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G017082F03AtanMagnitude = N3.frac (662561679502732336687) (87836416487500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt5 : (1 : Int) * 87836416487500000000 < (662561679502732336687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574725263015232336686 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87836416487500000000 * (662561679502732336687 : Int) = (87836416487500000000 : Int) * 1 * (662561679502732336687 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082F03AtanMagnitude) = N3.frac (87836416487500000000) (662561679502732336687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082F03AtanReduced = N3.frac (87836416487500000000) (662561679502732336687) := rfl
  have hInt14 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87836416487500000000 : Int) * 662561679502732336687 = (87836416487500000000 : Int) * 662561679502732336687 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082F03AtanMagnitude) = q11EdgeS004G017082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082F03AtanIndex_exact : atIdx q11EdgeS004G017082F03AtanReduced = q11EdgeS004G017082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G017082F03AtanReduced = N3.frac (87836416487500000000) (662561679502732336687) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (662561679502732336687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662561679502732336686 rfl
  have hInt12 : (1 : Int) * 662561679502732336687 ≤ (87836416487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40129652397267663313 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (662561679502732336687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662561679502732336686 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (87836416487500000000 : Int) * 8 < (3 : Int) * 662561679502732336687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284993706608197010060 rfl
  have hBridge25 : q11EdgeS004G017082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G017082F03AtanIndex]
theorem q11EdgeS004G017082F03AtanRatio_exact : (q11EdgeS004G017082F03AtanReduced - (q11EdgeS004G017082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082F03AtanReduced * ((q11EdgeS004G017082F03AtanIndex : Rat) / 4)) = q11EdgeS004G017082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G017082F03AtanReduced = N3.frac (87836416487500000000) (662561679502732336687) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G017082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G017082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2650246718010929346748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87836416487500000000 : Int) * 4 - (1 : Int) * 662561679502732336687) * (2650246718010929346748 : Int) = (-311216013552732336687 : Int) * 662561679502732336687 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082F03AtanReduced - ((q11EdgeS004G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-311216013552732336687) (2650246718010929346748) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87836416487500000000 : Int) * (1 : Int) * (662561679502732336687 : Int) = (21959104121875000000 : Int) * 662561679502732336687 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082F03AtanReduced * ((q11EdgeS004G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (21959104121875000000) (662561679502732336687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 662561679502732336687 + (21959104121875000000 : Int) * 1) * (662561679502732336687 : Int) = (684520783624607336687 : Int) * 1 * 662561679502732336687 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082F03AtanReduced * ((q11EdgeS004G017082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (684520783624607336687) (662561679502732336687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2650246718010929346748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (662561679502732336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2738083134498429346748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (684520783624607336687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-311216013552732336687 : Int) * 662561679502732336687 * (2738083134498429346748 : Int) = (-311216013552732336687 : Int) * 2650246718010929346748 * (684520783624607336687 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082F03AtanReduced - ((q11EdgeS004G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F03AtanReduced * ((q11EdgeS004G017082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-311216013552732336687) (2738083134498429346748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082F03AtanRatio = N3.frac (-311216013552732336687) (2738083134498429346748) := rfl
  have hInt35 : (2738083134498429346748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2738083134498429346748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-311216013552732336687 : Int) * 2738083134498429346748 = (-311216013552732336687 : Int) * 2738083134498429346748 := rfl
  have hBridge38 : ((q11EdgeS004G017082F03AtanReduced - ((q11EdgeS004G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F03AtanReduced * ((q11EdgeS004G017082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082F03AtanDown_exact : rdn q11EdgeS004G017082F03AtanRatio = q11EdgeS004G017082F03AtanDown := by
  have hBridge1 : q11EdgeS004G017082F03AtanRatio = N3.frac (-311216013552732336687) (2738083134498429346748) := rfl
  have hInt2 : 0 < (2738083134498429346748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-124972693978 : Int) * 2738083134498429346748 ≤ (-311216013552732336687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2672816949636800465432 rfl
  have hInt4 : (-311216013552732336687 : Int) * 1099511627776 < ((-124972693978 : Int)+1) * 2738083134498429346748 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65266184861628881315 rfl
  have hBridge5 : (rdn q11EdgeS004G017082F03AtanRatio) = N3.frac (-124972693978) 1099511627776 := root129_rdn_cert (-124972693978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124972693978 : Int) * 549755813888 = (-62486346989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082F03AtanRatio) = q11EdgeS004G017082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082F03AtanUp_exact : rup q11EdgeS004G017082F03AtanRatio = q11EdgeS004G017082F03AtanUp := by
  have hBridge1 : q11EdgeS004G017082F03AtanRatio = N3.frac (-311216013552732336687) (2738083134498429346748) := rfl
  have hInt2 : 0 < (2738083134498429346748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-124972693977 : Int)-1) * 2738083134498429346748 < (-311216013552732336687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2672816949636800465431 rfl
  have hInt4 : (-311216013552732336687 : Int) * 1099511627776 ≤ (-124972693977 : Int) * 2738083134498429346748 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65266184861628881316 rfl
  have hBridge5 : (rup q11EdgeS004G017082F03AtanRatio) = N3.frac (-124972693977) 1099511627776 := root129_rup_cert (-124972693977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F03AtanUp = N3.frac (-124972693977) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124972693977 : Int) * 1099511627776 = (-124972693977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082F03AtanRatio) = q11EdgeS004G017082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082F03AtanH0 : Rat := ((790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607 : Rat) / (315 * 2 ^ 390))
def q11EdgeS004G017082F03AtanH1 : Rat := ((869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793 : Rat) / (315 * 2 ^ 312))
def q11EdgeS004G017082F03AtanH2 : Rat := ((1723350120518805896902438702701385493945285071615370010830970553099974647 : Rat) / (315 * 2 ^ 234))
def q11EdgeS004G017082F03AtanH3 : Rat := ((813921454742088833484876083621583677912469654509 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G017082F03AtanH4 : Rat := ((299036828354542076922445 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G017082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F03AtanP1 : Rat := ((3904543560029709366121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G017082F03AtanP2 : Rat := ((15245460412169476628319748107955311622586641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G017082F03AtanP3 : Rat := ((59526564272024208562744740640790800797357561044284033090512589561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G017082F03AtanP4 : Rat := ((232424063179026708199644638042835841260929772040623570724800070102726294814827551662881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G017082F03AtanP5 : Rat := ((907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G017082F03AtanP6 : Rat := ((3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G017082F03AtanH6_exact : hsum (-q11EdgeS004G017082F03AtanDown ^ 2) 6 0 = q11EdgeS004G017082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge8 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (-3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082F03AtanH5_exact : hsum (-q11EdgeS004G017082F03AtanDown ^ 2) 5 1 = q11EdgeS004G017082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge8 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (-3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3904543560029709366121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH6)) = q11EdgeS004G017082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F03AtanDown ^ 2) 5 0 q11EdgeS004G017082F03AtanH6 q11EdgeS004G017082F03AtanH5 q11EdgeS004G017082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be8be3821c8ac456 : q11EdgeS004G017082F03AtanH4 = N3.frac (299036828354542076922445) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanH4_exact : hsum (-q11EdgeS004G017082F03AtanDown ^ 2) 4 2 = q11EdgeS004G017082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge8 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (-3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F03AtanH4 = N3.frac (299036828354542076922445) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be8be3821c8ac456
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3904543560029709366121 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-354958505457246306011 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH5) = N3.frac (-354958505457246306011) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-354958505457246306011 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299036828354542076922445 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH5)) = N3.frac (299036828354542076922445) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299036828354542076922445 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299036828354542076922445 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH5)) = q11EdgeS004G017082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F03AtanDown ^ 2) 4 1 q11EdgeS004G017082F03AtanH5 q11EdgeS004G017082F03AtanH4 q11EdgeS004G017082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d2a960c5f02b9fda : q11EdgeS004G017082F03AtanH3 = N3.frac (813921454742088833484876083621583677912469654509) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanH3_exact : hsum (-q11EdgeS004G017082F03AtanDown ^ 2) 3 3 = q11EdgeS004G017082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge8 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (-3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F03AtanH3 = N3.frac (813921454742088833484876083621583677912469654509) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2a960c5f02b9fda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F03AtanH4 = N3.frac (299036828354542076922445) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be8be3821c8ac456
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3904543560029709366121 : Int) * (299036828354542076922445 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1167602322363436857813804968760788663427485845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH4) = N3.frac (-1167602322363436857813804968760788663427485845) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1167602322363436857813804968760788663427485845 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (813921454742088833484876083621583677912469654509 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH4)) = N3.frac (813921454742088833484876083621583677912469654509) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (813921454742088833484876083621583677912469654509 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (813921454742088833484876083621583677912469654509 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH4)) = q11EdgeS004G017082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F03AtanDown ^ 2) 3 2 q11EdgeS004G017082F03AtanH4 q11EdgeS004G017082F03AtanH3 q11EdgeS004G017082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ca1afce3ebf5a46f : q11EdgeS004G017082F03AtanH2 = N3.frac (1723350120518805896902438702701385493945285071615370010830970553099974647) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanH2_exact : hsum (-q11EdgeS004G017082F03AtanDown ^ 2) 2 4 = q11EdgeS004G017082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge8 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (-3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F03AtanH2 = N3.frac (1723350120518805896902438702701385493945285071615370010830970553099974647) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ca1afce3ebf5a46f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F03AtanH3 = N3.frac (813921454742088833484876083621583677912469654509) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2a960c5f02b9fda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3904543560029709366121 : Int) * (813921454742088833484876083621583677912469654509 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-3177991774483235506223954918484984014478877874313480213997110259489589 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH3) = N3.frac (-3177991774483235506223954918484984014478877874313480213997110259489589) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-3177991774483235506223954918484984014478877874313480213997110259489589 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1723350120518805896902438702701385493945285071615370010830970553099974647 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH3)) = N3.frac (1723350120518805896902438702701385493945285071615370010830970553099974647) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1723350120518805896902438702701385493945285071615370010830970553099974647 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1723350120518805896902438702701385493945285071615370010830970553099974647 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH3)) = q11EdgeS004G017082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F03AtanDown ^ 2) 2 3 q11EdgeS004G017082F03AtanH3 q11EdgeS004G017082F03AtanH2 q11EdgeS004G017082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4bd36ce6c230a161 : q11EdgeS004G017082F03AtanH1 = N3.frac (869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanH1_exact : hsum (-q11EdgeS004G017082F03AtanDown ^ 2) 1 5 = q11EdgeS004G017082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge8 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (-3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F03AtanH1 = N3.frac (869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4bd36ce6c230a161
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F03AtanH2 = N3.frac (1723350120518805896902438702701385493945285071615370010830970553099974647) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ca1afce3ebf5a46f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3904543560029709366121 : Int) * (1723350120518805896902438702701385493945285071615370010830970553099974647 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-6728895614748127063325603663784257664697797552113510675741533054198805083714940338303540734287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH2) = N3.frac (-6728895614748127063325603663784257664697797552113510675741533054198805083714940338303540734287) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-6728895614748127063325603663784257664697797552113510675741533054198805083714940338303540734287 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH2)) = N3.frac (869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH2)) = q11EdgeS004G017082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F03AtanDown ^ 2) 1 4 q11EdgeS004G017082F03AtanH2 q11EdgeS004G017082F03AtanH1 q11EdgeS004G017082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_791efdd0c3b01293 : q11EdgeS004G017082F03AtanH0 = N3.frac (790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanH0_exact : hsum (-q11EdgeS004G017082F03AtanDown ^ 2) 0 6 = q11EdgeS004G017082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge8 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (-3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F03AtanH0 = N3.frac (790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_791efdd0c3b01293
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F03AtanH1 = N3.frac (869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4bd36ce6c230a161
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3904543560029709366121 : Int) * (869359537087187648919007518007321101840317729195732351997849751404133504318500910257052002735793 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-3394452181884187813876358101787033645271147740858003860772500724008838995736249154110871420003841461814493967868268953 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH1) = N3.frac (-3394452181884187813876358101787033645271147740858003860772500724008838995736249154110871420003841461814493967868268953) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-3394452181884187813876358101787033645271147740858003860772500724008838995736249154110871420003841461814493967868268953 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH1)) = N3.frac (790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F03AtanDown ^ 2)) * q11EdgeS004G017082F03AtanH1)) = q11EdgeS004G017082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F03AtanDown ^ 2) 0 5 q11EdgeS004G017082F03AtanH1 q11EdgeS004G017082F03AtanH0 q11EdgeS004G017082F03AtanH1_exact hBridge33
theorem q11EdgeS004G017082F03AtanP0_exact : (q11EdgeS004G017082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f7d8c543a5505c8d : q11EdgeS004G017082F03AtanP1 = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanP1_exact : (q11EdgeS004G017082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G017082F03AtanP1 = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f7d8c543a5505c8d
  have hBridge2 : q11EdgeS004G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge10 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3904543560029709366121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F03AtanP0 * (q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3904543560029709366121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3904543560029709366121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F03AtanP0 * (q11EdgeS004G017082F03AtanDown ^ 2)) = q11EdgeS004G017082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03AtanDown ^ 2) 0 q11EdgeS004G017082F03AtanP0 q11EdgeS004G017082F03AtanP1 q11EdgeS004G017082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2d652f0440d56399 : q11EdgeS004G017082F03AtanP2 = N3.frac (15245460412169476628319748107955311622586641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanP2_exact : (q11EdgeS004G017082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G017082F03AtanP2 = N3.frac (15245460412169476628319748107955311622586641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2d652f0440d56399
  have hBridge2 : q11EdgeS004G017082F03AtanP1 = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f7d8c543a5505c8d
  have hBridge3 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge10 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3904543560029709366121 : Int) * (3904543560029709366121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15245460412169476628319748107955311622586641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F03AtanP1 * (q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (15245460412169476628319748107955311622586641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15245460412169476628319748107955311622586641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15245460412169476628319748107955311622586641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F03AtanP1 * (q11EdgeS004G017082F03AtanDown ^ 2)) = q11EdgeS004G017082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03AtanDown ^ 2) 1 q11EdgeS004G017082F03AtanP1 q11EdgeS004G017082F03AtanP2 q11EdgeS004G017082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4bb4eb7ef9f69cb3 : q11EdgeS004G017082F03AtanP3 = N3.frac (59526564272024208562744740640790800797357561044284033090512589561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanP3_exact : (q11EdgeS004G017082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G017082F03AtanP3 = N3.frac (59526564272024208562744740640790800797357561044284033090512589561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4bb4eb7ef9f69cb3
  have hBridge2 : q11EdgeS004G017082F03AtanP2 = N3.frac (15245460412169476628319748107955311622586641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2d652f0440d56399
  have hBridge3 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge10 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15245460412169476628319748107955311622586641 : Int) * (3904543560029709366121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (59526564272024208562744740640790800797357561044284033090512589561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F03AtanP2 * (q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (59526564272024208562744740640790800797357561044284033090512589561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59526564272024208562744740640790800797357561044284033090512589561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (59526564272024208562744740640790800797357561044284033090512589561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F03AtanP2 * (q11EdgeS004G017082F03AtanDown ^ 2)) = q11EdgeS004G017082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03AtanDown ^ 2) 2 q11EdgeS004G017082F03AtanP2 q11EdgeS004G017082F03AtanP3 q11EdgeS004G017082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c83cfc6853597462 : q11EdgeS004G017082F03AtanP4 = N3.frac (232424063179026708199644638042835841260929772040623570724800070102726294814827551662881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanP4_exact : (q11EdgeS004G017082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G017082F03AtanP4 = N3.frac (232424063179026708199644638042835841260929772040623570724800070102726294814827551662881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c83cfc6853597462
  have hBridge2 : q11EdgeS004G017082F03AtanP3 = N3.frac (59526564272024208562744740640790800797357561044284033090512589561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4bb4eb7ef9f69cb3
  have hBridge3 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge10 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59526564272024208562744740640790800797357561044284033090512589561 : Int) * (3904543560029709366121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (232424063179026708199644638042835841260929772040623570724800070102726294814827551662881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F03AtanP3 * (q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (232424063179026708199644638042835841260929772040623570724800070102726294814827551662881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232424063179026708199644638042835841260929772040623570724800070102726294814827551662881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (232424063179026708199644638042835841260929772040623570724800070102726294814827551662881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F03AtanP3 * (q11EdgeS004G017082F03AtanDown ^ 2)) = q11EdgeS004G017082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03AtanDown ^ 2) 3 q11EdgeS004G017082F03AtanP3 q11EdgeS004G017082F03AtanP4 q11EdgeS004G017082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9daffb30997c9565 : q11EdgeS004G017082F03AtanP5 = N3.frac (907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanP5_exact : (q11EdgeS004G017082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G017082F03AtanP5 = N3.frac (907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9daffb30997c9565
  have hBridge2 : q11EdgeS004G017082F03AtanP4 = N3.frac (232424063179026708199644638042835841260929772040623570724800070102726294814827551662881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c83cfc6853597462
  have hBridge3 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge10 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232424063179026708199644638042835841260929772040623570724800070102726294814827551662881 : Int) * (3904543560029709366121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F03AtanP4 * (q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F03AtanP4 * (q11EdgeS004G017082F03AtanDown ^ 2)) = q11EdgeS004G017082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03AtanDown ^ 2) 4 q11EdgeS004G017082F03AtanP4 q11EdgeS004G017082F03AtanP5 q11EdgeS004G017082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f371b3c49fa06cb5 : q11EdgeS004G017082F03AtanP6 = N3.frac (3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanP6_exact : (q11EdgeS004G017082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G017082F03AtanP6 = N3.frac (3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f371b3c49fa06cb5
  have hBridge2 : q11EdgeS004G017082F03AtanP5 = N3.frac (907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9daffb30997c9565
  have hBridge3 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62486346989 : Int) * (-62486346989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3904543560029709366121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F03AtanDown ^ 2) = (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanDown) := pow_two q11EdgeS004G017082F03AtanDown
  have hBridge10 : (q11EdgeS004G017082F03AtanDown ^ 2) = N3.frac (3904543560029709366121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (907509879081607032157237805401026363446254755922606822348146600954953915479104670928776795228190573994654601 : Int) * (3904543560029709366121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F03AtanP5 * (q11EdgeS004G017082F03AtanDown ^ 2)) = N3.frac (3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F03AtanP5 * (q11EdgeS004G017082F03AtanDown ^ 2)) = q11EdgeS004G017082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F03AtanDown ^ 2) 5 q11EdgeS004G017082F03AtanP5 q11EdgeS004G017082F03AtanP6 q11EdgeS004G017082F03AtanP5_exact hBridge19
def q11EdgeS004G017082F03AtanSeries : QI := ⟨((-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991 : Rat) / (4095 * 2 ^ 507)), ((-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS004G017082F03AtanShifted : QI := ⟨((21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777 : Rat) / (390529632568359375 * 2 ^ 507)), ((21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G017082F03AtanPositive : QI := ⟨((235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721 : Rat) / (390529632568359375 * 2 ^ 507)), ((235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G017082F03AtanValue : QI := ⟨((1582190588813 : Rat) / 1099511627776), ((1582190588815 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0c35a10a512febeb : q11EdgeS004G017082F03AtanSeries.lo = N3.frac (-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_690c41aafed8147d : q11EdgeS004G017082F03AtanSeries.hi = N3.frac (-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanSeries_exact : atser q11EdgeS004G017082F03AtanRatio = q11EdgeS004G017082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082F03AtanRatio q11EdgeS004G017082F03AtanDown q11EdgeS004G017082F03AtanUp q11EdgeS004G017082F03AtanH0 q11EdgeS004G017082F03AtanP6 q11EdgeS004G017082F03AtanSeries
    q11EdgeS004G017082F03AtanDown_exact q11EdgeS004G017082F03AtanUp_exact q11EdgeS004G017082F03AtanH0_exact q11EdgeS004G017082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F03AtanDown = N3.frac (-62486346989) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082F03AtanUp = N3.frac (-124972693977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082F03AtanH0 = N3.frac (790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_791efdd0c3b01293
  have hBridge7 : q11EdgeS004G017082F03AtanP6 = N3.frac (3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f371b3c49fa06cb5
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-62486346989 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62486346988 rfl
  have hBridge11 : q11EdgeS004G017082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-62486346989 : Int) * (790949992737428513105669090317108220665136395951725400965065094305584911917647516772000736278476057856847126316717141607 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (-49423575697137988037503172800566804319546093212452408297948212949750786806689124125609435206860335483371789224553900821819251071323 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanH0) = N3.frac (-49423575697137988037503172800566804319546093212452408297948212949750786806689124125609435206860335483371789224553900821819251071323) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G017082F03AtanDown) = N3.frac (62486346989) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-62486346989) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (62486346989 : Int) * (3543411854031428995116315683022518303185015056817784320461462107920428653074274871544525864279574491067655456262087895038046172721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (221414862635943690700353688184607614993422354705505621194518493877791270017617041212894645518858612154126599914691937134963964505247832287069 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G017082F03AtanDown) * q11EdgeS004G017082F03AtanP6) = N3.frac (221414862635943690700353688184607614993422354705505621194518493877791270017617041212894645518858612154126599914691937134963964505247832287069) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (221414862635943690700353688184607614993422354705505621194518493877791270017617041212894645518858612154126599914691937134963964505247832287069 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (221414862635943690700353688184607614993422354705505621194518493877791270017617041212894645518858612154126599914691937134963964505247832287069 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G017082F03AtanDown) * q11EdgeS004G017082F03AtanP6) / (13 : Rat)) = N3.frac (221414862635943690700353688184607614993422354705505621194518493877791270017617041212894645518858612154126599914691937134963964505247832287069) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-49423575697137988037503172800566804319546093212452408297948212949750786806689124125609435206860335483371789224553900821819251071323 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (221414862635943690700353688184607614993422354705505621194518493877791270017617041212894645518858612154126599914691937134963964505247832287069 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanH0) - (((-q11EdgeS004G017082F03AtanDown) * q11EdgeS004G017082F03AtanP6) / (13 : Rat))) = N3.frac (-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-49423575697137988037503172800566804319546093212452408297948212949750786806689124125609435206860335483371789224553900821819251071323 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (221414862635943690700353688184607614993422354705505621194518493877791270017617041212894645518858612154126599914691937134963964505247832287069 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-194185669463261935797804987804553927084718160783553530766739283126226528661937636145023946355005120598981794195465716271139827272842892736474528503499493521 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanH0) + (((-q11EdgeS004G017082F03AtanDown) * q11EdgeS004G017082F03AtanP6) / (13 : Rat))) = N3.frac (-194185669463261935797804987804553927084718160783553530766739283126226528661937636145023946355005120598981794195465716271139827272842892736474528503499493521) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-124972693977 : Int) * 549755813888 - (-62486346989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G017082F03AtanUp - q11EdgeS004G017082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-194185669463261935797804987804553927084718160783553530766739283126226528661937636145023946355005120598981794195465716271139827272842892736474528503499493521 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanH0) + (((-q11EdgeS004G017082F03AtanDown) * q11EdgeS004G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F03AtanUp - q11EdgeS004G017082F03AtanDown)) = N3.frac (-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G017082F03AtanSeries.lo = N3.frac (-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c35a10a512febeb
  have hBridge53 : q11EdgeS004G017082F03AtanSeries.hi = N3.frac (-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_690c41aafed8147d
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanH0) - (((-q11EdgeS004G017082F03AtanDown) * q11EdgeS004G017082F03AtanP6) / (13 : Rat))) = q11EdgeS004G017082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G017082F03AtanDown * q11EdgeS004G017082F03AtanH0) + (((-q11EdgeS004G017082F03AtanDown) * q11EdgeS004G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F03AtanUp - q11EdgeS004G017082F03AtanDown)) = q11EdgeS004G017082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cb5c7337a923bfb8 : q11EdgeS004G017082F03AtanShifted.lo = N3.frac (21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3ad845c8ffd0d88 : q11EdgeS004G017082F03AtanShifted.hi = N3.frac (21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanShifted_exact : atanS q11EdgeS004G017082F03AtanReduced = q11EdgeS004G017082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082F03AtanReduced q11EdgeS004G017082F03AtanRatio q11EdgeS004G017082F03AtanIndex q11EdgeS004G017082F03AtanSeries q11EdgeS004G017082F03AtanShifted
    q11EdgeS004G017082F03AtanIndex_exact q11EdgeS004G017082F03AtanRatio_exact q11EdgeS004G017082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082F03AtanSeries.lo = N3.frac (-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c35a10a512febeb
  have hBridge9 : q11EdgeS004G017082F03AtanSeries.hi = N3.frac (-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_690c41aafed8147d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-194185669463401427161265632329695149908274463580999386850203751667579075313080644645135045090969244225658675121122816029086083193237920034112834637840346991 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G017082F03AtanSeries.lo) = N3.frac (21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-194185669461701442595468075184008560793702167616800538897328509583408139044058498294625149942115392389503644827558063526640051867477065165624103023967113361 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G017082F03AtanSeries.hi) = N3.frac (21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082F03AtanShifted.lo = N3.frac (21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb5c7337a923bfb8
  have hBridge21 : q11EdgeS004G017082F03AtanShifted.hi = N3.frac (21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3ad845c8ffd0d88
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G017082F03AtanSeries.lo) = q11EdgeS004G017082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G017082F03AtanSeries.hi) = q11EdgeS004G017082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fd4667c15506967b : q11EdgeS004G017082F03AtanPositive.lo = N3.frac (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56cc68ba5a25fdf9 : q11EdgeS004G017082F03AtanPositive.hi = N3.frac (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F03AtanPositive_exact : atanP q11EdgeS004G017082F03AtanMagnitude = q11EdgeS004G017082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082F03AtanMagnitude q11EdgeS004G017082F03AtanReduced q11EdgeS004G017082F03AtanShifted q11EdgeS004G017082F03AtanPositive
    q11EdgeS004G017082F03AtanReduced_exact q11EdgeS004G017082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F03AtanMagnitude = N3.frac (662561679502732336687) (87836416487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt7 : (1 : Int) * 87836416487500000000 < (662561679502732336687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574725263015232336686 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082F03AtanShifted.lo = N3.frac (21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb5c7337a923bfb8
  have hBridge24 : q11EdgeS004G017082F03AtanShifted.hi = N3.frac (21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3ad845c8ffd0d88
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (21566765241876811111754389586133199565967030511507531893967831190012424500891732979811381781888776115419762659141626438523502373080562960383666723023867980168312299920959 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F03AtanShifted.hi) = N3.frac (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (21566765241714687949558314338582590686902039229313665479313386278639400328191492810523468065543866422128073740384011888078856600674417994055130284248288889549638463971777 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F03AtanShifted.lo) = N3.frac (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082F03AtanPositive.lo = N3.frac (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd4667c15506967b
  have hBridge46 : q11EdgeS004G017082F03AtanPositive.hi = N3.frac (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56cc68ba5a25fdf9
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F03AtanShifted.hi) = q11EdgeS004G017082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F03AtanShifted.lo) = q11EdgeS004G017082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082F03AtanValue_exact : atanI q11EdgeS004G017082F03AtanArgument = q11EdgeS004G017082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082F03AtanArgument q11EdgeS004G017082F03AtanMagnitude q11EdgeS004G017082F03AtanPositive q11EdgeS004G017082F03AtanValue
    q11EdgeS004G017082F03AtanMagnitude_exact q11EdgeS004G017082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F03AtanArgument = N3.frac (662561679502732336687) (87836416487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt7 : (0 : Int) * 87836416487500000000 ≤ (662561679502732336687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 662561679502732336687 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F03AtanPositive.lo = N3.frac (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd4667c15506967b
  have hBridge10 : q11EdgeS004G017082F03AtanPositive.hi = N3.frac (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56cc68ba5a25fdf9
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1582190588813 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140995121696614066938229758495887699441221672846979611126183617300174543454293292683260419795312480112521422057575014850321342547027405227012887504574013814730082532458496 rfl
  have hInt13 : (235461965431734882447072055591705472940796028947076525255887707768978799244943468243206706238573397085559871862318923703635468856719375953491330746554156524264892153782721 : Int) * 1099511627776 < ((1582190588813 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22634450316748981861868041900950905640896847398947516717249953895548941607683542060965544902863515047792066364084634695366458546178169535601618360641986185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS004G017082F03AtanPositive.lo) = N3.frac (1582190588813) 1099511627776 := root129_rdn_cert (1582190588813 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1582190588815 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 155621852549213265834599180710944668650956345771844990071002650212938359923885849752892498090142490899891132474315211751370469203924105969748380927725594748904886457335807 rfl
  have hInt17 : (235461965431897005610086278699322897063861509231254584695952745281581459056860876268473237380228190952572690604567418229881682071233819167548306190795763488696638519057983 : Int) * 1099511627776 ≤ (1582190588815 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8007719464149782965498619685893936431162174474082137772430920982785125138090984991333466608033504260422355947344437794317331889281468792866124937490405251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS004G017082F03AtanPositive.hi) = N3.frac (1582190588815) 1099511627776 := root129_rup_cert (1582190588815 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082F03AtanValue.lo = N3.frac (1582190588813) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082F03AtanValue.hi = N3.frac (1582190588815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1582190588813 : Int) * 1099511627776 = (1582190588813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082F03AtanPositive.lo) = q11EdgeS004G017082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1582190588815 : Int) * 1099511627776 = (1582190588815 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082F03AtanPositive.hi) = q11EdgeS004G017082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082F03 : EV := ⟨⟨((5680936710355 : Rat) / 1099511627776), ((5680936710363 : Rat) / 1099511627776)⟩, ⟨((3808009518149 : Rat) / 2199023255552), ((3808009518151 : Rat) / 2199023255552)⟩, ⟨((1582190588813 : Rat) / 1099511627776), ((1582190588815 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082F03AtU_exact : edge q11EdgeS004G017082F03U q11EdgeS004G017082Y = q11EdgeS004G017082F03 := by
  refine q11Edge082_exact q11EdgeS004G017082F03U q11EdgeS004G017082Y q11EdgeS004G017082F03LogArgument q11EdgeS004G017082F03AtanArgument q11EdgeS004G017082F03LogValue q11EdgeS004G017082F03AtanValue q11EdgeS004G017082F03
    q11EdgeS004G017082F03LogArgument_exact q11EdgeS004G017082F03AtanArgument_exact q11EdgeS004G017082F03LogValue_exact q11EdgeS004G017082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F03U = N3.frac (1987685038508197010061) (354871197835153445000) := rfl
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
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (1987685038508197010061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1987685038508197010061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082F03LogValue.lo = N3.frac (3808009518149) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G017082F03LogValue.hi = N3.frac (3808009518151) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3808009518149 : Int) * (2199023255552 : Int) = (3808009518149 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.lo) = N3.frac (3808009518149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3808009518151 : Int) * (2199023255552 : Int) = (3808009518151 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.hi) = N3.frac (3808009518151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082F03AtanValue.lo = N3.frac (1582190588813) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082F03AtanValue.hi = N3.frac (1582190588815) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3808009518149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1608986262597 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.lo) - (1 : Rat)) = N3.frac (1608986262597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1987685038508197010061 : Int) * (1608986262597 : Int) * (780370016765096983253368176640000 : Int) = (3198157921329277931567018396988417 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.lo) - (1 : Rat))) = N3.frac (3198157921329277931567018396988417) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1582190588813 : Int) * (2438656302390928072666775552 : Int) = (2605761591029653617268828125 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082F03AtanValue.lo) = N3.frac (2605761591029653617268828125) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3198157921329277931567018396988417 : Int) * 2438656302390928072666775552 + (2605761591029653617268828125 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (4032001630458767089093043396988417 : Int) * 780370016765096983253368176640000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F03AtanValue.lo)) = N3.frac (4032001630458767089093043396988417) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3808009518151 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1608986262599 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.hi) - (1 : Rat)) = N3.frac (1608986262599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1987685038508197010061 : Int) * (1608986262599 : Int) * (780370016765096983253368176640000 : Int) = (3198157921333253301644034791008539 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.hi) - (1 : Rat))) = N3.frac (3198157921333253301644034791008539) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1582190588815 : Int) * (2438656302390928072666775552 : Int) = (2605761591032947482887109375 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082F03AtanValue.hi) = N3.frac (2605761591032947482887109375) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3198157921333253301644034791008539 : Int) * 2438656302390928072666775552 + (2605761591032947482887109375 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (4032001630463796496167909791008539 : Int) * 780370016765096983253368176640000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F03AtanValue.hi)) = N3.frac (4032001630463796496167909791008539) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5680936710355 : Int) * 780370016765096983253368176640000 ≤ (4032001630458767089093043396988417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18768952825426065656794780270592 rfl
  have hInt80 : (4032001630458767089093043396988417 : Int) * 1099511627776 < ((5680936710355 : Int)+1) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761601063939670917596573396369407 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F03AtanValue.lo))) = N3.frac (5680936710355) 1099511627776 := root129_rdn_cert (5680936710355 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5680936710363 : Int)-1) * 780370016765096983253368176640000 < (4032001630463796496167909791008539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86070395104226769666950261899263 rfl
  have hInt84 : (4032001630463796496167909791008539 : Int) * 1099511627776 ≤ (5680936710363 : Int) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 694299621660870213586417914740736 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F03AtanValue.hi))) = N3.frac (5680936710363) 1099511627776 := root129_rup_cert (5680936710363 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082F03.g.lo = N3.frac (5680936710355) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5680936710355 : Int) * 1099511627776 = (5680936710355 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F03AtanValue.lo))) = q11EdgeS004G017082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082F03.g.hi = N3.frac (5680936710363) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5680936710363 : Int) * 1099511627776 = (5680936710363 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F03AtanValue.hi))) = q11EdgeS004G017082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082F03.l.lo = N3.frac (3808009518149) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3808009518149 : Int) * 2199023255552 = (3808009518149 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.lo) = q11EdgeS004G017082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082F03.l.hi = N3.frac (3808009518151) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3808009518151 : Int) * 2199023255552 = (3808009518151 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F03LogValue.hi) = q11EdgeS004G017082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082F03.a.lo = N3.frac (1582190588813) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1582190588813 : Int) * 1099511627776 = (1582190588813 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082F03AtanValue.lo = q11EdgeS004G017082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082F03.a.hi = N3.frac (1582190588815) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1582190588815 : Int) * 1099511627776 = (1582190588815 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082F03AtanValue.hi = q11EdgeS004G017082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082F03_exact : edge (q11EdgeS004G017082X + frequencyEdge 3) q11EdgeS004G017082Y = q11EdgeS004G017082F03 := by
  rw [q11EdgeS004G017082F03U_exact]
  exact q11EdgeS004G017082F03AtU_exact

end Li2Lean.P0.Q11Data
end
