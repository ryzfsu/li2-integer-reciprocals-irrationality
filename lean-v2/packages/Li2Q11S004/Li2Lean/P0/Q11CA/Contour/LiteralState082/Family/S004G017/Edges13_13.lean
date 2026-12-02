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
def q11EdgeS004G017082F04U : Rat := ((2342556236343350455061 : Rat) / 354871197835153445000)
def q11EdgeS004G017082F04LogArgument : Rat := ((5557006844983413251929962405782595780513721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082F04AtanArgument : Rat := ((2342556236343350455061 : Rat) / 263509249462500000000)
theorem q11EdgeS004G017082F04U_exact : q11EdgeS004G017082X + frequencyEdge 4 = q11EdgeS004G017082F04U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 2 + (9 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (2342556236343350455061 : Int) * 354871197835153445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G017082X + frequencyEdge 4) = N3.frac (2342556236343350455061) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082F04U = N3.frac (2342556236343350455061) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2342556236343350455061 : Int) * 354871197835153445000 = (2342556236343350455061 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X + frequencyEdge 4) = q11EdgeS004G017082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082F04LogArgument_exact : q11EdgeS004G017082F04U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082F04LogArgument := by
  have hBridge1 : q11EdgeS004G017082F04U = N3.frac (2342556236343350455061) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2342556236343350455061 : Int) * (2342556236343350455061 : Int) * (125933567052956615109128606695368025000000 : Int) = (5487569720431123195391056155782595780513721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082F04U * q11EdgeS004G017082F04U) = N3.frac (5487569720431123195391056155782595780513721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04U ^ 2) = (q11EdgeS004G017082F04U * q11EdgeS004G017082F04U) := pow_two q11EdgeS004G017082F04U
  have hBridge8 : (q11EdgeS004G017082F04U ^ 2) = N3.frac (5487569720431123195391056155782595780513721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5487569720431123195391056155782595780513721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (5557006844983413251929962405782595780513721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082F04U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (5557006844983413251929962405782595780513721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082F04LogArgument = N3.frac (5557006844983413251929962405782595780513721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5557006844983413251929962405782595780513721 : Int) * 125933567052956615109128606695368025000000 = (5557006844983413251929962405782595780513721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082F04U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082F04AtanArgument_exact : q11EdgeS004G017082F04U / q11EdgeS004G017082Y = q11EdgeS004G017082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G017082F04U = N3.frac (2342556236343350455061) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2342556236343350455061 : Int) * 70974239567030689 * (263509249462500000000 : Int) = (2342556236343350455061 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082F04U / q11EdgeS004G017082Y) = N3.frac (2342556236343350455061) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082F04AtanArgument = N3.frac (2342556236343350455061) (263509249462500000000) := rfl
  have hInt10 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2342556236343350455061 : Int) * 263509249462500000000 = (2342556236343350455061 : Int) * 263509249462500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082F04U / q11EdgeS004G017082Y) = q11EdgeS004G017082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082F04LogK : Int := 6
def q11EdgeS004G017082F04LogDown : Rat := ((379043700919 : Rat) / 549755813888)
def q11EdgeS004G017082F04LogUp : Rat := ((758087401839 : Rat) / 1099511627776)
def q11EdgeS004G017082F04LogY : Rat := ((-170712112969 : Rat) / 928799514807)
theorem q11EdgeS004G017082F04LogK_exact : logRed q11EdgeS004G017082F04LogArgument = q11EdgeS004G017082F04LogK := by
  have hBridge1 : q11EdgeS004G017082F04LogArgument = N3.frac (5557006844983413251929962405782595780513721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11944795799089296848374321312478432763319 : Int) * 5557006844983413251929962405782595780513721 + (527081965283774303538067583467490226139817 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082F04LogArgument.num = (5557006844983413251929962405782595780513721 : Int) ∧ q11EdgeS004G017082F04LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (-11944795799089296848374321312478432763319) (527081965283774303538067583467490226139817) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5557006844983413251929962405782595780513721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5557006844983413251929962405782595780513721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5557006844983413251929962405782595780513721 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5557006844983413251929962405782595780513721 : Int) * 1 * (4029874145694611683492115414251776800000000 : Int) = (5557006844983413251929962405782595780513721 : Int) * 125933567052956615109128606695368025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082F04LogArgument / pow2z (5 : Int)) = N3.frac (5557006844983413251929962405782595780513721) (4029874145694611683492115414251776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (4029874145694611683492115414251776800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4029874145694611683492115414251776799999999 rfl
  have hInt41 : (4 : Int) * 4029874145694611683492115414251776800000000 < (5557006844983413251929962405782595780513721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551523952171793021821425560340680141541162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G017082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G017082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5557006844983413251929962405782595780513721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G017082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G017082F04LogDown_exact : rdn (q11EdgeS004G017082F04LogArgument / pow2z q11EdgeS004G017082F04LogK) = q11EdgeS004G017082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogArgument = N3.frac (5557006844983413251929962405782595780513721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8059748291389223366984230828503553600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5557006844983413251929962405782595780513721 : Int) * 1 * (8059748291389223366984230828503553600000000 : Int) = (5557006844983413251929962405782595780513721 : Int) * 125933567052956615109128606695368025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F04LogArgument / pow2z q11EdgeS004G017082F04LogK) = N3.frac (5557006844983413251929962405782595780513721) (8059748291389223366984230828503553600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8059748291389223366984230828503553600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (758087401838 : Int) * 8059748291389223366984230828503553600000000 ≤ (5557006844983413251929962405782595780513721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570714480288600031385819629099081412714496 rfl
  have hInt18 : (5557006844983413251929962405782595780513721 : Int) * 1099511627776 < ((758087401838 : Int)+1) * 8059748291389223366984230828503553600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5489033811100623335598411199404472187285503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082F04LogArgument / pow2z q11EdgeS004G017082F04LogK)) = N3.frac (758087401838) 1099511627776 := root129_rdn_cert (758087401838 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F04LogDown = N3.frac (379043700919) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (758087401838 : Int) * 549755813888 = (379043700919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082F04LogArgument / pow2z q11EdgeS004G017082F04LogK)) = q11EdgeS004G017082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F04LogUp_exact : rup (q11EdgeS004G017082F04LogArgument / pow2z q11EdgeS004G017082F04LogK) = q11EdgeS004G017082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogArgument = N3.frac (5557006844983413251929962405782595780513721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8059748291389223366984230828503553600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5557006844983413251929962405782595780513721 : Int) * 1 * (8059748291389223366984230828503553600000000 : Int) = (5557006844983413251929962405782595780513721 : Int) * 125933567052956615109128606695368025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F04LogArgument / pow2z q11EdgeS004G017082F04LogK) = N3.frac (5557006844983413251929962405782595780513721) (8059748291389223366984230828503553600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8059748291389223366984230828503553600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((758087401839 : Int)-1) * 8059748291389223366984230828503553600000000 < (5557006844983413251929962405782595780513721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2570714480288600031385819629099081412714495 rfl
  have hInt18 : (5557006844983413251929962405782595780513721 : Int) * 1099511627776 ≤ (758087401839 : Int) * 8059748291389223366984230828503553600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5489033811100623335598411199404472187285504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082F04LogArgument / pow2z q11EdgeS004G017082F04LogK)) = N3.frac (758087401839) 1099511627776 := root129_rup_cert (758087401839 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F04LogUp = N3.frac (758087401839) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (758087401839 : Int) * 1099511627776 = (758087401839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082F04LogArgument / pow2z q11EdgeS004G017082F04LogK)) = q11EdgeS004G017082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F04LogY_exact : logCoordinate q11EdgeS004G017082F04LogDown = q11EdgeS004G017082F04LogY := by
  have hBridge1 : q11EdgeS004G017082F04LogDown = N3.frac (379043700919) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((379043700919 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-170712112969 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082F04LogDown - (1 : Rat)) = N3.frac (-170712112969) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((379043700919 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (928799514807 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082F04LogDown + (1 : Rat)) = N3.frac (928799514807) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-170712112969 : Int) * 549755813888 * (928799514807 : Int) = (-170712112969 : Int) * 549755813888 * (928799514807 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082F04LogDown - (1 : Rat)) / (q11EdgeS004G017082F04LogDown + (1 : Rat))) = N3.frac (-170712112969) (928799514807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082F04LogDown = ((q11EdgeS004G017082F04LogDown - (1 : Rat)) / (q11EdgeS004G017082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082F04LogDown = N3.frac (-170712112969) (928799514807) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt23 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-170712112969 : Int) * 928799514807 = (-170712112969 : Int) * 928799514807 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082F04LogDown = q11EdgeS004G017082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082F04LogH0 : Rat := ((62018723142293268909369453369343833238055916238905710158225507414029648762491772608022317692050293933856452192164742277956 : Rat) / 61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955)
def q11EdgeS004G017082F04LogH1 : Rat := ((24183690848429713779195872985928690878771949319365926931163469100643868526346460448998369781071641 : Rat) / 71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795)
def q11EdgeS004G017082F04LogH2 : Rat := ((16886227112186899384538461561543232521715838338873242856000568340992490016 : Rat) / 82389402623494890656102166540274847766015343886392294851423768636371336955)
def q11EdgeS004G017082F04LogH3 : Rat := ((2802400815170070764711448477269140264892621890525 : Rat) / 19101056530264938240074785218320079313952973745359)
def q11EdgeS004G017082F04LogH4 : Rat := ((361171761310813714691644 : Rat) / 3163117975254301578239913)
def q11EdgeS004G017082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F04LogP1 : Rat := ((29142625514340617994961 : Rat) / 862668538705718612247249)
def q11EdgeS004G017082F04LogP2 : Rat := ((849292621869096769537071944688399251821391521 : Rat) / 744197007672659931431485138376106986257908068001)
def q11EdgeS004G017082F04LogP3 : Rat := ((24750616831223578234042273305977540565907163157949921701171986125681 : Rat) / 641995345118142005112484414599544268306613069244615284556548846517179249)
def q11EdgeS004G017082F04LogP4 : Rat := ((721297957561284588360874771959729602734572534325889539291805397845425265342985572770693441 : Rat) / 553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001)
def q11EdgeS004G017082F04LogP5 : Rat := ((21020516261467268527454605794439539103518568910648476437828578320999349748476616977248613492921757431295013750801 : Rat) / 477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249)
def q11EdgeS004G017082F04LogP6 : Rat := ((612593033526047880966113880931596918415247581840412926084868155342445553877688090906681886038929061805353429576974169834188760727713761 : Rat) / 412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001)
theorem q11EdgeS004G017082F04LogH6_exact : hsum (q11EdgeS004G017082F04LogY ^ 2) 6 0 = q11EdgeS004G017082F04LogH6 := by
  have hBridge1 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt2 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge6 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge8 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082F04LogH5_exact : hsum (q11EdgeS004G017082F04LogY ^ 2) 5 1 = q11EdgeS004G017082F04LogH5 := by
  have hBridge1 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt2 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge6 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge8 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29142625514340617994961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 862668538705718612247249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH6)) = q11EdgeS004G017082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 5 0 q11EdgeS004G017082F04LogH6 q11EdgeS004G017082F04LogH5 q11EdgeS004G017082F04LogH6_exact hBridge32
theorem q11EdgeS004G017082F04LogH4_exact : hsum (q11EdgeS004G017082F04LogY ^ 2) 4 2 = q11EdgeS004G017082F04LogH4 := by
  have hBridge1 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt2 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge6 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge8 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogH4 = N3.frac (361171761310813714691644) (3163117975254301578239913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9489353925762904734719739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29142625514340617994961 : Int) * (1 : Int) * (9489353925762904734719739 : Int) = (29142625514340617994961 : Int) * 862668538705718612247249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH5) = N3.frac (29142625514340617994961) (9489353925762904734719739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9489353925762904734719739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3163117975254301578239913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9489353925762904734719739 + (29142625514340617994961 : Int) * 9) * (3163117975254301578239913 : Int) = (361171761310813714691644 : Int) * 9 * 9489353925762904734719739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH5)) = N3.frac (361171761310813714691644) (3163117975254301578239913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3163117975254301578239913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3163117975254301578239913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361171761310813714691644 : Int) * 3163117975254301578239913 = (361171761310813714691644 : Int) * 3163117975254301578239913 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH5)) = q11EdgeS004G017082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 4 1 q11EdgeS004G017082F04LogH5 q11EdgeS004G017082F04LogH4 q11EdgeS004G017082F04LogH5_exact hBridge32
theorem q11EdgeS004G017082F04LogH3_exact : hsum (q11EdgeS004G017082F04LogY ^ 2) 3 3 = q11EdgeS004G017082F04LogH3 := by
  have hBridge1 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt2 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge6 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge8 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogH3 = N3.frac (2802400815170070764711448477269140264892621890525) (19101056530264938240074785218320079313952973745359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F04LogH4 = N3.frac (361171761310813714691644) (3163117975254301578239913) := rfl
  have hInt19 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3163117975254301578239913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2728722361466419748582112174045725616278996249337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29142625514340617994961 : Int) * (361171761310813714691644 : Int) * (2728722361466419748582112174045725616278996249337 : Int) = (10525493386235859447048043317630664087660805884 : Int) * 862668538705718612247249 * 3163117975254301578239913 := rfl
  have hBridge23 : ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH4) = N3.frac (10525493386235859447048043317630664087660805884) (2728722361466419748582112174045725616278996249337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2728722361466419748582112174045725616278996249337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19101056530264938240074785218320079313952973745359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2728722361466419748582112174045725616278996249337 + (10525493386235859447048043317630664087660805884 : Int) * 7) * (19101056530264938240074785218320079313952973745359 : Int) = (2802400815170070764711448477269140264892621890525 : Int) * 7 * 2728722361466419748582112174045725616278996249337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH4)) = N3.frac (2802400815170070764711448477269140264892621890525) (19101056530264938240074785218320079313952973745359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19101056530264938240074785218320079313952973745359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19101056530264938240074785218320079313952973745359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2802400815170070764711448477269140264892621890525 : Int) * 19101056530264938240074785218320079313952973745359 = (2802400815170070764711448477269140264892621890525 : Int) * 19101056530264938240074785218320079313952973745359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH4)) = q11EdgeS004G017082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 3 2 q11EdgeS004G017082F04LogH4 q11EdgeS004G017082F04LogH3 q11EdgeS004G017082F04LogH4_exact hBridge32
theorem q11EdgeS004G017082F04LogH2_exact : hsum (q11EdgeS004G017082F04LogY ^ 2) 2 4 = q11EdgeS004G017082F04LogH2 := by
  have hBridge1 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt2 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge6 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge8 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogH2 = N3.frac (16886227112186899384538461561543232521715838338873242856000568340992490016) (82389402623494890656102166540274847766015343886392294851423768636371336955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F04LogH3 = N3.frac (2802400815170070764711448477269140264892621890525) (19101056530264938240074785218320079313952973745359) := rfl
  have hInt19 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19101056530264938240074785218320079313952973745359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16477880524698978131220433308054969553203068777278458970284753727274267391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29142625514340617994961 : Int) * (2802400815170070764711448477269140264892621890525 : Int) * (16477880524698978131220433308054969553203068777278458970284753727274267391 : Int) = (81669317497584250663605650697652593702553912318956777143162922743644525 : Int) * 862668538705718612247249 * 19101056530264938240074785218320079313952973745359 := rfl
  have hBridge23 : ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH3) = N3.frac (81669317497584250663605650697652593702553912318956777143162922743644525) (16477880524698978131220433308054969553203068777278458970284753727274267391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16477880524698978131220433308054969553203068777278458970284753727274267391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82389402623494890656102166540274847766015343886392294851423768636371336955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16477880524698978131220433308054969553203068777278458970284753727274267391 + (81669317497584250663605650697652593702553912318956777143162922743644525 : Int) * 5) * (82389402623494890656102166540274847766015343886392294851423768636371336955 : Int) = (16886227112186899384538461561543232521715838338873242856000568340992490016 : Int) * 5 * 16477880524698978131220433308054969553203068777278458970284753727274267391 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH3)) = N3.frac (16886227112186899384538461561543232521715838338873242856000568340992490016) (82389402623494890656102166540274847766015343886392294851423768636371336955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82389402623494890656102166540274847766015343886392294851423768636371336955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82389402623494890656102166540274847766015343886392294851423768636371336955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16886227112186899384538461561543232521715838338873242856000568340992490016 : Int) * 82389402623494890656102166540274847766015343886392294851423768636371336955 = (16886227112186899384538461561543232521715838338873242856000568340992490016 : Int) * 82389402623494890656102166540274847766015343886392294851423768636371336955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH3)) = q11EdgeS004G017082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 2 3 q11EdgeS004G017082F04LogH3 q11EdgeS004G017082F04LogH2 q11EdgeS004G017082F04LogH3_exact hBridge32
theorem q11EdgeS004G017082F04LogH1_exact : hsum (q11EdgeS004G017082F04LogY ^ 2) 1 5 = q11EdgeS004G017082F04LogH1 := by
  have hBridge1 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt2 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge6 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge8 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogH1 = N3.frac (24183690848429713779195872985928690878771949319365926931163469100643868526346460448998369781071641) (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F04LogH2 = N3.frac (16886227112186899384538461561543232521715838338873242856000568340992490016) (82389402623494890656102166540274847766015343886392294851423768636371336955) := rfl
  have hInt19 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82389402623494890656102166540274847766015343886392294851423768636371336955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29142625514340617994961 : Int) * (16886227112186899384538461561543232521715838338873242856000568340992490016 : Int) * (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 : Int) = (492108993080568227161810645893991025002870974398812202013584607778251322458457184318008730809376 : Int) * 862668538705718612247249 * 82389402623494890656102166540274847766015343886392294851423768636371336955 := rfl
  have hBridge23 : ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH2) = N3.frac (492108993080568227161810645893991025002870974398812202013584607778251322458457184318008730809376) (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 + (492108993080568227161810645893991025002870974398812202013584607778251322458457184318008730809376 : Int) * 3) * (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 : Int) = (24183690848429713779195872985928690878771949319365926931163469100643868526346460448998369781071641 : Int) * 3 * 71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH2)) = N3.frac (24183690848429713779195872985928690878771949319365926931163469100643868526346460448998369781071641) (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24183690848429713779195872985928690878771949319365926931163469100643868526346460448998369781071641 : Int) * 71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 = (24183690848429713779195872985928690878771949319365926931163469100643868526346460448998369781071641 : Int) * 71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH2)) = q11EdgeS004G017082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 1 4 q11EdgeS004G017082F04LogH2 q11EdgeS004G017082F04LogH1 q11EdgeS004G017082F04LogH2_exact hBridge32
theorem q11EdgeS004G017082F04LogH0_exact : hsum (q11EdgeS004G017082F04LogY ^ 2) 0 6 = q11EdgeS004G017082F04LogH0 := by
  have hBridge1 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt2 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge6 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge8 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F04LogH0 = N3.frac (62018723142293268909369453369343833238055916238905710158225507414029648762491772608022317692050293933856452192164742277956) (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F04LogH1 = N3.frac (24183690848429713779195872985928690878771949319365926931163469100643868526346460448998369781071641) (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795) := rfl
  have hInt19 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29142625514340617994961 : Int) * (24183690848429713779195872985928690878771949319365926931163469100643868526346460448998369781071641 : Int) * (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 : Int) = (704776245950373483904859824546033641919671546075719266981516166996328769455556331896134412087222111784034748887318001001 : Int) * 862668538705718612247249 * 71074745566047436656102187020104099561307235034901344187449653478596851611664009794041083150786795 := rfl
  have hBridge23 : ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH1) = N3.frac (704776245950373483904859824546033641919671546075719266981516166996328769455556331896134412087222111784034748887318001001) (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 + (704776245950373483904859824546033641919671546075719266981516166996328769455556331896134412087222111784034748887318001001 : Int) * 1) * (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 : Int) = (62018723142293268909369453369343833238055916238905710158225507414029648762491772608022317692050293933856452192164742277956 : Int) * 1 * 61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH1)) = N3.frac (62018723142293268909369453369343833238055916238905710158225507414029648762491772608022317692050293933856452192164742277956) (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62018723142293268909369453369343833238055916238905710158225507414029648762491772608022317692050293933856452192164742277956 : Int) * 61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 = (62018723142293268909369453369343833238055916238905710158225507414029648762491772608022317692050293933856452192164742277956 : Int) * 61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F04LogY ^ 2) * q11EdgeS004G017082F04LogH1)) = q11EdgeS004G017082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 0 5 q11EdgeS004G017082F04LogH1 q11EdgeS004G017082F04LogH0 q11EdgeS004G017082F04LogH1_exact hBridge32
theorem q11EdgeS004G017082F04LogP0_exact : (q11EdgeS004G017082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F04LogP0 := by
  have hBridge1 : q11EdgeS004G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082F04LogP1_exact : (q11EdgeS004G017082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F04LogP1 := by
  have hBridge1 : q11EdgeS004G017082F04LogP1 = N3.frac (29142625514340617994961) (862668538705718612247249) := rfl
  have hBridge2 : q11EdgeS004G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt4 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge8 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge10 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29142625514340617994961 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 1 * 862668538705718612247249 := rfl
  have hBridge15 : (q11EdgeS004G017082F04LogP0 * (q11EdgeS004G017082F04LogY ^ 2)) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29142625514340617994961 : Int) * 862668538705718612247249 = (29142625514340617994961 : Int) * 862668538705718612247249 := rfl
  have hBridge19 : (q11EdgeS004G017082F04LogP0 * (q11EdgeS004G017082F04LogY ^ 2)) = q11EdgeS004G017082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 0 q11EdgeS004G017082F04LogP0 q11EdgeS004G017082F04LogP1 q11EdgeS004G017082F04LogP0_exact hBridge19
theorem q11EdgeS004G017082F04LogP2_exact : (q11EdgeS004G017082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F04LogP2 := by
  have hBridge1 : q11EdgeS004G017082F04LogP2 = N3.frac (849292621869096769537071944688399251821391521) (744197007672659931431485138376106986257908068001) := rfl
  have hBridge2 : q11EdgeS004G017082F04LogP1 = N3.frac (29142625514340617994961) (862668538705718612247249) := rfl
  have hBridge3 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt4 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge8 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge10 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge9.trans hBridge8
  have hInt11 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (744197007672659931431485138376106986257908068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29142625514340617994961 : Int) * (29142625514340617994961 : Int) * (744197007672659931431485138376106986257908068001 : Int) = (849292621869096769537071944688399251821391521 : Int) * 862668538705718612247249 * 862668538705718612247249 := rfl
  have hBridge15 : (q11EdgeS004G017082F04LogP1 * (q11EdgeS004G017082F04LogY ^ 2)) = N3.frac (849292621869096769537071944688399251821391521) (744197007672659931431485138376106986257908068001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (744197007672659931431485138376106986257908068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (744197007672659931431485138376106986257908068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (849292621869096769537071944688399251821391521 : Int) * 744197007672659931431485138376106986257908068001 = (849292621869096769537071944688399251821391521 : Int) * 744197007672659931431485138376106986257908068001 := rfl
  have hBridge19 : (q11EdgeS004G017082F04LogP1 * (q11EdgeS004G017082F04LogY ^ 2)) = q11EdgeS004G017082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 1 q11EdgeS004G017082F04LogP1 q11EdgeS004G017082F04LogP2 q11EdgeS004G017082F04LogP1_exact hBridge19
theorem q11EdgeS004G017082F04LogP3_exact : (q11EdgeS004G017082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F04LogP3 := by
  have hBridge1 : q11EdgeS004G017082F04LogP3 = N3.frac (24750616831223578234042273305977540565907163157949921701171986125681) (641995345118142005112484414599544268306613069244615284556548846517179249) := rfl
  have hBridge2 : q11EdgeS004G017082F04LogP2 = N3.frac (849292621869096769537071944688399251821391521) (744197007672659931431485138376106986257908068001) := rfl
  have hBridge3 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt4 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge8 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge10 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge9.trans hBridge8
  have hInt11 : (744197007672659931431485138376106986257908068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (641995345118142005112484414599544268306613069244615284556548846517179249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (849292621869096769537071944688399251821391521 : Int) * (29142625514340617994961 : Int) * (641995345118142005112484414599544268306613069244615284556548846517179249 : Int) = (24750616831223578234042273305977540565907163157949921701171986125681 : Int) * 744197007672659931431485138376106986257908068001 * 862668538705718612247249 := rfl
  have hBridge15 : (q11EdgeS004G017082F04LogP2 * (q11EdgeS004G017082F04LogY ^ 2)) = N3.frac (24750616831223578234042273305977540565907163157949921701171986125681) (641995345118142005112484414599544268306613069244615284556548846517179249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (641995345118142005112484414599544268306613069244615284556548846517179249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (641995345118142005112484414599544268306613069244615284556548846517179249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24750616831223578234042273305977540565907163157949921701171986125681 : Int) * 641995345118142005112484414599544268306613069244615284556548846517179249 = (24750616831223578234042273305977540565907163157949921701171986125681 : Int) * 641995345118142005112484414599544268306613069244615284556548846517179249 := rfl
  have hBridge19 : (q11EdgeS004G017082F04LogP2 * (q11EdgeS004G017082F04LogY ^ 2)) = q11EdgeS004G017082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 2 q11EdgeS004G017082F04LogP2 q11EdgeS004G017082F04LogP3 q11EdgeS004G017082F04LogP2_exact hBridge19
theorem q11EdgeS004G017082F04LogP4_exact : (q11EdgeS004G017082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F04LogP4 := by
  have hBridge1 : q11EdgeS004G017082F04LogP4 = N3.frac (721297957561284588360874771959729602734572534325889539291805397845425265342985572770693441) (553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001) := rfl
  have hBridge2 : q11EdgeS004G017082F04LogP3 = N3.frac (24750616831223578234042273305977540565907163157949921701171986125681) (641995345118142005112484414599544268306613069244615284556548846517179249) := rfl
  have hBridge3 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt4 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge8 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge10 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge9.trans hBridge8
  have hInt11 : (641995345118142005112484414599544268306613069244615284556548846517179249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24750616831223578234042273305977540565907163157949921701171986125681 : Int) * (29142625514340617994961 : Int) * (553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001 : Int) = (721297957561284588360874771959729602734572534325889539291805397845425265342985572770693441 : Int) * 641995345118142005112484414599544268306613069244615284556548846517179249 * 862668538705718612247249 := rfl
  have hBridge15 : (q11EdgeS004G017082F04LogP3 * (q11EdgeS004G017082F04LogY ^ 2)) = N3.frac (721297957561284588360874771959729602734572534325889539291805397845425265342985572770693441) (553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (721297957561284588360874771959729602734572534325889539291805397845425265342985572770693441 : Int) * 553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001 = (721297957561284588360874771959729602734572534325889539291805397845425265342985572770693441 : Int) * 553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001 := rfl
  have hBridge19 : (q11EdgeS004G017082F04LogP3 * (q11EdgeS004G017082F04LogY ^ 2)) = q11EdgeS004G017082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 3 q11EdgeS004G017082F04LogP3 q11EdgeS004G017082F04LogP4 q11EdgeS004G017082F04LogP3_exact hBridge19
theorem q11EdgeS004G017082F04LogP5_exact : (q11EdgeS004G017082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F04LogP5 := by
  have hBridge1 : q11EdgeS004G017082F04LogP5 = N3.frac (21020516261467268527454605794439539103518568910648476437828578320999349748476616977248613492921757431295013750801) (477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249) := rfl
  have hBridge2 : q11EdgeS004G017082F04LogP4 = N3.frac (721297957561284588360874771959729602734572534325889539291805397845425265342985572770693441) (553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001) := rfl
  have hBridge3 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt4 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge8 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge10 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge9.trans hBridge8
  have hInt11 : (553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (721297957561284588360874771959729602734572534325889539291805397845425265342985572770693441 : Int) * (29142625514340617994961 : Int) * (477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249 : Int) = (21020516261467268527454605794439539103518568910648476437828578320999349748476616977248613492921757431295013750801 : Int) * 553829186228941064852744314442369606971225208064166318343763533599455986584394881512008440136001 * 862668538705718612247249 := rfl
  have hBridge15 : (q11EdgeS004G017082F04LogP4 * (q11EdgeS004G017082F04LogY ^ 2)) = N3.frac (21020516261467268527454605794439539103518568910648476437828578320999349748476616977248613492921757431295013750801) (477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21020516261467268527454605794439539103518568910648476437828578320999349748476616977248613492921757431295013750801 : Int) * 477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249 = (21020516261467268527454605794439539103518568910648476437828578320999349748476616977248613492921757431295013750801 : Int) * 477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249 := rfl
  have hBridge19 : (q11EdgeS004G017082F04LogP4 * (q11EdgeS004G017082F04LogY ^ 2)) = q11EdgeS004G017082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 4 q11EdgeS004G017082F04LogP4 q11EdgeS004G017082F04LogP5 q11EdgeS004G017082F04LogP4_exact hBridge19
theorem q11EdgeS004G017082F04LogP6_exact : (q11EdgeS004G017082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F04LogP6 := by
  have hBridge1 : q11EdgeS004G017082F04LogP6 = N3.frac (612593033526047880966113880931596918415247581840412926084868155342445553877688090906681886038929061805353429576974169834188760727713761) (412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001) := rfl
  have hBridge2 : q11EdgeS004G017082F04LogP5 = N3.frac (21020516261467268527454605794439539103518568910648476437828578320999349748476616977248613492921757431295013750801) (477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249) := rfl
  have hBridge3 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hInt4 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge8 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge10 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge9.trans hBridge8
  have hInt11 : (477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21020516261467268527454605794439539103518568910648476437828578320999349748476616977248613492921757431295013750801 : Int) * (29142625514340617994961 : Int) * (412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001 : Int) = (612593033526047880966113880931596918415247581840412926084868155342445553877688090906681886038929061805353429576974169834188760727713761 : Int) * 477771014776697886432191638011411425424438270333740188762940191535324571374308178775009220363348611600564291765798111249 * 862668538705718612247249 := rfl
  have hBridge15 : (q11EdgeS004G017082F04LogP5 * (q11EdgeS004G017082F04LogY ^ 2)) = N3.frac (612593033526047880966113880931596918415247581840412926084868155342445553877688090906681886038929061805353429576974169834188760727713761) (412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (612593033526047880966113880931596918415247581840412926084868155342445553877688090906681886038929061805353429576974169834188760727713761 : Int) * 412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001 = (612593033526047880966113880931596918415247581840412926084868155342445553877688090906681886038929061805353429576974169834188760727713761 : Int) * 412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001 := rfl
  have hBridge19 : (q11EdgeS004G017082F04LogP5 * (q11EdgeS004G017082F04LogY ^ 2)) = q11EdgeS004G017082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04LogY ^ 2) 5 q11EdgeS004G017082F04LogP5 q11EdgeS004G017082F04LogP6 q11EdgeS004G017082F04LogP5_exact hBridge19
def q11EdgeS004G017082F04LogPositive : QI := ⟨((2081958462679 : Rat) / 549755813888), ((1040979231651 : Rat) / 274877906944)⟩
theorem q11EdgeS004G017082F04LogPositive_exact : logPos q11EdgeS004G017082F04LogArgument q11EdgeS004G017082F04LogK = q11EdgeS004G017082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082F04LogArgument q11EdgeS004G017082F04LogK q11EdgeS004G017082F04LogDown q11EdgeS004G017082F04LogUp q11EdgeS004G017082F04LogY q11EdgeS004G017082F04LogH0 q11EdgeS004G017082F04LogP6 q11EdgeS004G017082F04LogPositive
    q11EdgeS004G017082F04LogDown_exact q11EdgeS004G017082F04LogUp_exact q11EdgeS004G017082F04LogY_exact q11EdgeS004G017082F04LogH0_exact q11EdgeS004G017082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F04LogDown = N3.frac (379043700919) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082F04LogUp = N3.frac (758087401839) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082F04LogY = N3.frac (-170712112969) (928799514807) := rfl
  have hBridge7 : q11EdgeS004G017082F04LogH0 = N3.frac (62018723142293268909369453369343833238055916238905710158225507414029648762491772608022317692050293933856452192164742277956) (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955) := rfl
  have hBridge8 : q11EdgeS004G017082F04LogP6 = N3.frac (612593033526047880966113880931596918415247581840412926084868155342445553877688090906681886038929061805353429576974169834188760727713761) (412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (379043700919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379043700918 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (928799514807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928799514806 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-170712112969 : Int) * 1 < (0 : Int) * 928799514807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170712112968 rfl
  have hBridge16 : q11EdgeS004G017082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082F04LogY) = N3.frac (170712112969) (928799514807) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-170712112969) (928799514807))
  have hInt18 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-170712112969 : Int) * (62018723142293268909369453369343833238055916238905710158225507414029648762491772608022317692050293933856452192164742277956 : Int) * (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 : Int) = (-10587347271260303183784573546145202141138498642914873185470163686241176455057886535393765653518497131266158080458375180413195070411364 : Int) * 928799514807 * 61313946896342895425464593544797799596136244692829990891243991247033319993036216276126183279963071822072417443277424276955 := rfl
  have hBridge22 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0) = N3.frac (-10587347271260303183784573546145202141138498642914873185470163686241176455057886535393765653518497131266158080458375180413195070411364) (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10587347271260303183784573546145202141138498642914873185470163686241176455057886535393765653518497131266158080458375180413195070411364 : Int) * (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 : Int) = (-21174694542520606367569147092290404282276997285829746370940327372482352910115773070787531307036994262532316160916750360826390140822728 : Int) * 1 * 56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) = N3.frac (-21174694542520606367569147092290404282276997285829746370940327372482352910115773070787531307036994262532316160916750360826390140822728) (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382812171928655138938071086731680669525077069330616172592811015235843706971862457394076590614266679677430357110692679407622691225282222786151869035792142807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170712112969 : Int) * (612593033526047880966113880931596918415247581840412926084868155342445553877688090906681886038929061805353429576974169834188760727713761 : Int) * (382812171928655138938071086731680669525077069330616172592811015235843706971862457394076590614266679677430357110692679407622691225282222786151869035792142807 : Int) = (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409 : Int) * 928799514807 * 412158023153362259676319924487913212305288853758215971256344484297365500283722692241969000400443465729755410129101406305686176679667683596204001 := rfl
  have hBridge32 : ((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) = N3.frac (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409) (382812171928655138938071086731680669525077069330616172592811015235843706971862457394076590614266679677430357110692679407622691225282222786151869035792142807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (928799514807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-170712112969 : Int) * (-170712112969 : Int) * (862668538705718612247249 : Int) = (29142625514340617994961 : Int) * 928799514807 * 928799514807 := rfl
  have hBridge37 : (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) = N3.frac (29142625514340617994961) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082F04LogY ^ 2) = (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogY) := pow_two q11EdgeS004G017082F04LogY
  have hBridge39 : (q11EdgeS004G017082F04LogY ^ 2) = N3.frac (29142625514340617994961) (862668538705718612247249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 862668538705718612247249 - (29142625514340617994961 : Int) * 1) * (862668538705718612247249 : Int) = (833525913191377994252288 : Int) * 1 * 862668538705718612247249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2)) = N3.frac (833525913191377994252288) (862668538705718612247249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (382812171928655138938071086731680669525077069330616172592811015235843706971862457394076590614266679677430357110692679407622691225282222786151869035792142807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (862668538705718612247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (369880030244682285541191176877181583270715296459944260240358742518958612461124804181579856028078500964615256647194588249351986486056848100812553682979651584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (833525913191377994252288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409 : Int) * 862668538705718612247249 * (369880030244682285541191176877181583270715296459944260240358742518958612461124804181579856028078500964615256647194588249351986486056848100812553682979651584 : Int) = (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409 : Int) * 382812171928655138938071086731680669525077069330616172592811015235843706971862457394076590614266679677430357110692679407622691225282222786151869035792142807 * (833525913191377994252288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))) = N3.frac (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409) (369880030244682285541191176877181583270715296459944260240358742518958612461124804181579856028078500964615256647194588249351986486056848100812553682979651584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (369880030244682285541191176877181583270715296459944260240358742518958612461124804181579856028078500964615256647194588249351986486056848100812553682979651584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409 : Int) * (184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792 : Int) = (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409 : Int) * 1 * 369880030244682285541191176877181583270715296459944260240358742518958612461124804181579856028078500964615256647194588249351986486056848100812553682979651584 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2)))) = N3.frac (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409) (184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G017082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G017082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((758087401839 : Int) * 549755813888 - (379043700919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G017082F04LogUp - q11EdgeS004G017082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (758087401838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (379043700919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (758087401838 : Int) = (1 : Int) * 1099511627776 * (379043700919 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082F04LogUp - q11EdgeS004G017082F04LogDown) / q11EdgeS004G017082F04LogDown) = N3.frac (1) (758087401838) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21174694542520606367569147092290404282276997285829746370940327372482352910115773070787531307036994262532316160916750360826390140822728 : Int) * 184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792 - (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409 : Int) * 56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685) * (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) = (-26474484947916629161619844161589919500366007368030324804952858509823024501981549661129127378733736408606292039579904682767677351266512286822834418660503169961 : Int) * 56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 * 184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) = N3.frac (-26474484947916629161619844161589919500366007368030324804952858509823024501981549661129127378733736408606292039579904682767677351266512286822834418660503169961) (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26474484947916629161619844161589919500366007368030324804952858509823024501981549661129127378733736408606292039579904682767677351266512286822834418660503169961 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920) * (6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 : Int) = (25715438526019016532034896681290287243760773294702476571615363989810434580463830105919497298011738009675767726025163073486294084407870191302916135660112249705299577320955559 : Int) * 71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) + ((q11EdgeS004G017082F04LogK : Rat) * L2.lo)) = N3.frac (25715438526019016532034896681290287243760773294702476571615363989810434580463830105919497298011738009675767726025163073486294084407870191302916135660112249705299577320955559) (6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21174694542520606367569147092290404282276997285829746370940327372482352910115773070787531307036994262532316160916750360826390140822728 : Int) * 184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792 + (104577051143321090259590297702513788098076021643244644367407859416290206274299665383407419766423641930692677758916000361929023719819582216927866409 : Int) * 56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685) * (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) = (-26474484867392299781262604661705390269430390532511788139654482346918972751438090829918385033510023188460087752946542808402357072581164022561756111626046035031 : Int) * 56948364128225444793873054316965660483812564622567524291525648574898702487694410296045115367938456953218154754533635112332486791372685 * 184940015122341142770595588438590791635357648229972130120179371259479306230562402090789928014039250482307628323597294124675993243028424050406276841489825792 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) = N3.frac (-26474484867392299781262604661705390269430390532511788139654482346918972751438090829918385033510023188460087752946542808402357072581164022561756111626046035031) (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (758087401838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26474484867392299781262604661705390269430390532511788139654482346918972751438090829918385033510023188460087752946542808402357072581164022561756111626046035031 : Int) * 758087401838 + (1 : Int) * 71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920) * (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) = (-26474484867298376698449896372717970789315062866694310570714521732371598070897529319378552200999231720180084163997508910178668546294009340815593811329325487191 : Int) * 71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 * 758087401838 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) + ((q11EdgeS004G017082F04LogUp - q11EdgeS004G017082F04LogDown) / q11EdgeS004G017082F04LogDown)) = N3.frac (-26474484867298376698449896372717970789315062866694310570714521732371598070897529319378552200999231720180084163997508910178668546294009340815593811329325487191) (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26474484867298376698449896372717970789315062866694310570714521732371598070897529319378552200999231720180084163997508910178668546294009340815593811329325487191 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920) * (6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 : Int) = (25715438533707372212843646759854411994932936333969936342096093373742802100954632364349975620529810503920909004224819220604208229534214175471468739546008297519329127826006361 : Int) * 71201905822101339966679301548857454779612694568539270096269057934899532898766524804954122285405111435688436904584958238000257398565943259406416583973582929920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) + ((q11EdgeS004G017082F04LogUp - q11EdgeS004G017082F04LogDown) / q11EdgeS004G017082F04LogDown)) + ((q11EdgeS004G017082F04LogK : Rat) * L2.hi)) = N3.frac (25715438533707372212843646759854411994932936333969936342096093373742802100954632364349975620529810503920909004224819220604208229534214175471468739546008297519329127826006361) (6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4163916925358 : Int) * 6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 ≤ (25715438526019016532034896681290287243760773294702476571615363989810434580463830105919497298011738009675767726025163073486294084407870191302916135660112249705299577320955559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3161139553412261756367468650713623227363843087660836692346943389413221419877198804355481942205970709182286833725845040243712855782939392340201817751378553888619871846006784 rfl
  have hInt115 : (25715438526019016532034896681290287243760773294702476571615363989810434580463830105919497298011738009675767726025163073486294084407870191302916135660112249705299577320955559 : Int) * 1099511627776 < ((4163916925358 : Int)+1) * 6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3629203332759206975196032855029160774903297736517789377319829256050677515323160998363073726186698151795690623757919440156397140875952596357462117335213446111380128153993215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) + ((q11EdgeS004G017082F04LogK : Rat) * L2.lo))) = N3.frac (4163916925358) 1099511627776 := root129_rdn_cert (4163916925358 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4163916926604 : Int)-1) * 6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 < (25715438533707372212843646759854411994932936333969936342096093373742802100954632364349975620529810503920909004224819220604208229534214175471468739546008297519329127826006361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2620715796819173985816783958983487728601615855133498924446072135174072698461483741881478118780917963993545307541379659788738228332860912213509135273096159462630088440283135 rfl
  have hInt119 : (25715438533707372212843646759854411994932936333969936342096093373742802100954632364349975620529810503920909004224819220604208229534214175471468739546008297519329127826006361 : Int) * 1099511627776 ≤ (4163916926604 : Int) * 6790342886171468731563501505742784002267140824178626069666772645463898935200359802718555668392668860977977457483764480400109996658891988697663935086592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4169627089352294745746717546759296273665524969045127145220700510289826236738876060837077549611750896984432149942384820611371768326031076484154799813495840537369911559716864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) + ((q11EdgeS004G017082F04LogUp - q11EdgeS004G017082F04LogDown) / q11EdgeS004G017082F04LogDown)) + ((q11EdgeS004G017082F04LogK : Rat) * L2.hi))) = N3.frac (4163916926604) 1099511627776 := root129_rup_cert (4163916926604 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082F04LogPositive.lo = N3.frac (2081958462679) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G017082F04LogPositive.hi = N3.frac (1040979231651) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4163916925358 : Int) * 549755813888 = (2081958462679 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) + ((q11EdgeS004G017082F04LogK : Rat) * L2.lo))) = q11EdgeS004G017082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4163916926604 : Int) * 274877906944 = (1040979231651 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082F04LogY * q11EdgeS004G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F04LogY) * q11EdgeS004G017082F04LogP6) / ((1 : Rat) - (q11EdgeS004G017082F04LogY ^ 2))))) + ((q11EdgeS004G017082F04LogUp - q11EdgeS004G017082F04LogDown) / q11EdgeS004G017082F04LogDown)) + ((q11EdgeS004G017082F04LogK : Rat) * L2.hi))) = q11EdgeS004G017082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082F04LogValue : QI := ⟨((2081958462679 : Rat) / 549755813888), ((1040979231651 : Rat) / 274877906944)⟩
theorem q11EdgeS004G017082F04LogValue_exact : logI q11EdgeS004G017082F04LogArgument = q11EdgeS004G017082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082F04LogArgument q11EdgeS004G017082F04LogK q11EdgeS004G017082F04LogPositive q11EdgeS004G017082F04LogValue q11EdgeS004G017082F04LogK_exact q11EdgeS004G017082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F04LogArgument = N3.frac (5557006844983413251929962405782595780513721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (5557006844983413251929962405782595780513721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5557006844983413251929962405782595780513720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F04LogPositive.lo = N3.frac (2081958462679) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G017082F04LogPositive.hi = N3.frac (1040979231651) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G017082F04LogValue.lo = N3.frac (2081958462679) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G017082F04LogValue.hi = N3.frac (1040979231651) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2081958462679 : Int) * 549755813888 = (2081958462679 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G017082F04LogPositive.lo = q11EdgeS004G017082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1040979231651 : Int) * 274877906944 = (1040979231651 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G017082F04LogPositive.hi = q11EdgeS004G017082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082F04AtanMagnitude : Rat := ((2342556236343350455061 : Rat) / 263509249462500000000)
def q11EdgeS004G017082F04AtanReduced : Rat := ((263509249462500000000 : Rat) / 2342556236343350455061)
def q11EdgeS004G017082F04AtanRatio : Rat := ((263509249462500000000 : Rat) / 2342556236343350455061)
def q11EdgeS004G017082F04AtanDown : Rat := ((61840881195 : Rat) / 549755813888)
def q11EdgeS004G017082F04AtanUp : Rat := ((123681762391 : Rat) / 1099511627776)
def q11EdgeS004G017082F04AtanIndex : Nat := 0
theorem q11EdgeS004G017082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082F04AtanArgument = q11EdgeS004G017082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082F04AtanArgument = N3.frac (2342556236343350455061) (263509249462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (0 : Int) * 263509249462500000000 ≤ (2342556236343350455061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2342556236343350455061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082F04AtanMagnitude = N3.frac (2342556236343350455061) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2342556236343350455061 : Int) * 263509249462500000000 = (2342556236343350455061 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082F04AtanArgument = q11EdgeS004G017082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082F04AtanMagnitude = q11EdgeS004G017082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G017082F04AtanMagnitude = N3.frac (2342556236343350455061) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (1 : Int) * 263509249462500000000 < (2342556236343350455061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2079046986880850455060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263509249462500000000 * (2342556236343350455061 : Int) = (263509249462500000000 : Int) * 1 * (2342556236343350455061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082F04AtanMagnitude) = N3.frac (263509249462500000000) (2342556236343350455061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082F04AtanReduced = N3.frac (263509249462500000000) (2342556236343350455061) := rfl
  have hInt14 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263509249462500000000 : Int) * 2342556236343350455061 = (263509249462500000000 : Int) * 2342556236343350455061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082F04AtanMagnitude) = q11EdgeS004G017082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082F04AtanIndex_exact : atIdx q11EdgeS004G017082F04AtanReduced = q11EdgeS004G017082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G017082F04AtanReduced = N3.frac (263509249462500000000) (2342556236343350455061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2342556236343350455061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2342556236343350455060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263509249462500000000 : Int) * 8 < (1 : Int) * 2342556236343350455061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234482240643350455060 rfl
  have hBridge13 : q11EdgeS004G017082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G017082F04AtanIndex]
theorem q11EdgeS004G017082F04AtanRatio_exact : (q11EdgeS004G017082F04AtanReduced - (q11EdgeS004G017082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082F04AtanReduced * ((q11EdgeS004G017082F04AtanIndex : Rat) / 4)) = q11EdgeS004G017082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G017082F04AtanReduced = N3.frac (263509249462500000000) (2342556236343350455061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G017082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G017082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G017082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263509249462500000000 : Int) * 1 - (0 : Int) * 2342556236343350455061) * (2342556236343350455061 : Int) = (263509249462500000000 : Int) * 2342556236343350455061 * 1 := rfl
  have hBridge16 : (q11EdgeS004G017082F04AtanReduced - ((q11EdgeS004G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (263509249462500000000) (2342556236343350455061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263509249462500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2342556236343350455061 * 1 := rfl
  have hBridge22 : (q11EdgeS004G017082F04AtanReduced * ((q11EdgeS004G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082F04AtanReduced * ((q11EdgeS004G017082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263509249462500000000 : Int) * 1 * (2342556236343350455061 : Int) = (263509249462500000000 : Int) * 2342556236343350455061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082F04AtanReduced - ((q11EdgeS004G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F04AtanReduced * ((q11EdgeS004G017082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263509249462500000000) (2342556236343350455061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082F04AtanRatio = N3.frac (263509249462500000000) (2342556236343350455061) := rfl
  have hInt35 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2342556236343350455061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263509249462500000000 : Int) * 2342556236343350455061 = (263509249462500000000 : Int) * 2342556236343350455061 := rfl
  have hBridge38 : ((q11EdgeS004G017082F04AtanReduced - ((q11EdgeS004G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F04AtanReduced * ((q11EdgeS004G017082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082F04AtanDown_exact : rdn q11EdgeS004G017082F04AtanRatio = q11EdgeS004G017082F04AtanDown := by
  have hBridge1 : q11EdgeS004G017082F04AtanRatio = N3.frac (263509249462500000000) (2342556236343350455061) := rfl
  have hInt2 : 0 < (2342556236343350455061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123681762390 : Int) * 2342556236343350455061 ≤ (263509249462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1914474631047025044210 rfl
  have hInt4 : (263509249462500000000 : Int) * 1099511627776 < ((123681762390 : Int)+1) * 2342556236343350455061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428081605296325410850 rfl
  have hBridge5 : (rdn q11EdgeS004G017082F04AtanRatio) = N3.frac (123681762390) 1099511627776 := root129_rdn_cert (123681762390 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123681762390 : Int) * 549755813888 = (61840881195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082F04AtanRatio) = q11EdgeS004G017082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082F04AtanUp_exact : rup q11EdgeS004G017082F04AtanRatio = q11EdgeS004G017082F04AtanUp := by
  have hBridge1 : q11EdgeS004G017082F04AtanRatio = N3.frac (263509249462500000000) (2342556236343350455061) := rfl
  have hInt2 : 0 < (2342556236343350455061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123681762391 : Int)-1) * 2342556236343350455061 < (263509249462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914474631047025044209 rfl
  have hInt4 : (263509249462500000000 : Int) * 1099511627776 ≤ (123681762391 : Int) * 2342556236343350455061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428081605296325410851 rfl
  have hBridge5 : (rup q11EdgeS004G017082F04AtanRatio) = N3.frac (123681762391) 1099511627776 := root129_rup_cert (123681762391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F04AtanUp = N3.frac (123681762391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123681762391 : Int) * 1099511627776 = (123681762391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082F04AtanRatio) = q11EdgeS004G017082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082F04AtanH0 : Rat := ((193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G017082F04AtanH1 : Rat := ((637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G017082F04AtanH2 : Rat := ((2106712084734129544934769970185069004178935679125588541723766718866384293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G017082F04AtanH3 : Rat := ((994996051934266462382611773297246808524356870871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G017082F04AtanH4 : Rat := ((3290127352657463288789759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G017082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F04AtanP1 : Rat := ((3824294586974104628025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G017082F04AtanP2 : Rat := ((14625229087959437507255982571639723615400625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G017082F04AtanP3 : Rat := ((55931184434339497987111527744125974306315952295209883976977515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G017082F04AtanP4 : Rat := ((213897325875294840246478460053350267819000501548400041145492330669114996771679250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G017082F04AtanP5 : Rat := ((818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G017082F04AtanP6 : Rat := ((3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G017082F04AtanH6_exact : hsum (-q11EdgeS004G017082F04AtanDown ^ 2) 6 0 = q11EdgeS004G017082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge8 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (-3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082F04AtanH5_exact : hsum (-q11EdgeS004G017082F04AtanDown ^ 2) 5 1 = q11EdgeS004G017082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge8 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (-3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3824294586974104628025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH6)) = q11EdgeS004G017082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F04AtanDown ^ 2) 5 0 q11EdgeS004G017082F04AtanH6 q11EdgeS004G017082F04AtanH5 q11EdgeS004G017082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_04d67d0e27fb64dc : q11EdgeS004G017082F04AtanH4 = N3.frac (3290127352657463288789759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanH4_exact : hsum (-q11EdgeS004G017082F04AtanDown ^ 2) 4 2 = q11EdgeS004G017082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge8 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (-3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F04AtanH4 = N3.frac (3290127352657463288789759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04d67d0e27fb64dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3824294586974104628025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3824294586974104628025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH5) = N3.frac (-3824294586974104628025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3824294586974104628025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290127352657463288789759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH5)) = N3.frac (3290127352657463288789759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290127352657463288789759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290127352657463288789759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH5)) = q11EdgeS004G017082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F04AtanDown ^ 2) 4 1 q11EdgeS004G017082F04AtanH5 q11EdgeS004G017082F04AtanH4 q11EdgeS004G017082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba7594ac0f7b1001 : q11EdgeS004G017082F04AtanH3 = N3.frac (994996051934266462382611773297246808524356870871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanH3_exact : hsum (-q11EdgeS004G017082F04AtanDown ^ 2) 3 3 = q11EdgeS004G017082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge8 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (-3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F04AtanH3 = N3.frac (994996051934266462382611773297246808524356870871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba7594ac0f7b1001
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F04AtanH4 = N3.frac (3290127352657463288789759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04d67d0e27fb64dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3824294586974104628025 : Int) * (3290127352657463288789759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1398046247247041983203078456456823927013821775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH4) = N3.frac (-1398046247247041983203078456456823927013821775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1398046247247041983203078456456823927013821775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (994996051934266462382611773297246808524356870871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH4)) = N3.frac (994996051934266462382611773297246808524356870871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (994996051934266462382611773297246808524356870871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (994996051934266462382611773297246808524356870871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH4)) = q11EdgeS004G017082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F04AtanDown ^ 2) 3 2 q11EdgeS004G017082F04AtanH4 q11EdgeS004G017082F04AtanH3 q11EdgeS004G017082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_068b8aa3d4285f8c : q11EdgeS004G017082F04AtanH2 = N3.frac (2106712084734129544934769970185069004178935679125588541723766718866384293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanH2_exact : hsum (-q11EdgeS004G017082F04AtanDown ^ 2) 2 4 = q11EdgeS004G017082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge8 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (-3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F04AtanH2 = N3.frac (2106712084734129544934769970185069004178935679125588541723766718866384293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_068b8aa3d4285f8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F04AtanH3 = N3.frac (994996051934266462382611773297246808524356870871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba7594ac0f7b1001
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3824294586974104628025 : Int) * (994996051934266462382611773297246808524356870871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3805158015472820319026967079250967035201176860578103453258148412759775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH3) = N3.frac (-3805158015472820319026967079250967035201176860578103453258148412759775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3805158015472820319026967079250967035201176860578103453258148412759775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106712084734129544934769970185069004178935679125588541723766718866384293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH3)) = N3.frac (2106712084734129544934769970185069004178935679125588541723766718866384293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106712084734129544934769970185069004178935679125588541723766718866384293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106712084734129544934769970185069004178935679125588541723766718866384293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH3)) = q11EdgeS004G017082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F04AtanDown ^ 2) 2 3 q11EdgeS004G017082F04AtanH3 q11EdgeS004G017082F04AtanH2 q11EdgeS004G017082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_179124468dda3d78 : q11EdgeS004G017082F04AtanH1 = N3.frac (637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanH1_exact : hsum (-q11EdgeS004G017082F04AtanDown ^ 2) 1 5 = q11EdgeS004G017082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge8 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (-3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F04AtanH1 = N3.frac (637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_179124468dda3d78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F04AtanH2 = N3.frac (2106712084734129544934769970185069004178935679125588541723766718866384293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_068b8aa3d4285f8c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3824294586974104628025 : Int) * (2106712084734129544934769970185069004178935679125588541723766718866384293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1611337524392332571954479212304997487082796415129380156886573670836545896219710343881893522265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH2) = N3.frac (-1611337524392332571954479212304997487082796415129380156886573670836545896219710343881893522265) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1611337524392332571954479212304997487082796415129380156886573670836545896219710343881893522265 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH2)) = N3.frac (637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH2)) = q11EdgeS004G017082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F04AtanDown ^ 2) 1 4 q11EdgeS004G017082F04AtanH2 q11EdgeS004G017082F04AtanH1 q11EdgeS004G017082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_008aaeb97e42c2b0 : q11EdgeS004G017082F04AtanH0 = N3.frac (193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanH0_exact : hsum (-q11EdgeS004G017082F04AtanDown ^ 2) 0 6 = q11EdgeS004G017082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge8 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (-3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F04AtanH0 = N3.frac (193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_008aaeb97e42c2b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F04AtanH1 = N3.frac (637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_179124468dda3d78
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3824294586974104628025 : Int) * (637630838074909238004514184921895604509096330369698825489973887590267389206299159404948384644597 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-812829387512545737227425837109677225518504488497840796798511306909340854990695097060595010554935089273463927503676975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH1) = N3.frac (-812829387512545737227425837109677225518504488497840796798511306909340854990695097060595010554935089273463927503676975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-812829387512545737227425837109677225518504488497840796798511306909340854990695097060595010554935089273463927503676975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH1)) = N3.frac (193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F04AtanDown ^ 2)) * q11EdgeS004G017082F04AtanH1)) = q11EdgeS004G017082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F04AtanDown ^ 2) 0 5 q11EdgeS004G017082F04AtanH1 q11EdgeS004G017082F04AtanH0 q11EdgeS004G017082F04AtanH1_exact hBridge33
theorem q11EdgeS004G017082F04AtanP0_exact : (q11EdgeS004G017082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ecc9cd25ec65f1b : q11EdgeS004G017082F04AtanP1 = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanP1_exact : (q11EdgeS004G017082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G017082F04AtanP1 = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5ecc9cd25ec65f1b
  have hBridge2 : q11EdgeS004G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge10 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3824294586974104628025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F04AtanP0 * (q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3824294586974104628025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3824294586974104628025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F04AtanP0 * (q11EdgeS004G017082F04AtanDown ^ 2)) = q11EdgeS004G017082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04AtanDown ^ 2) 0 q11EdgeS004G017082F04AtanP0 q11EdgeS004G017082F04AtanP1 q11EdgeS004G017082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5335ed6482083c9a : q11EdgeS004G017082F04AtanP2 = N3.frac (14625229087959437507255982571639723615400625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanP2_exact : (q11EdgeS004G017082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G017082F04AtanP2 = N3.frac (14625229087959437507255982571639723615400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5335ed6482083c9a
  have hBridge2 : q11EdgeS004G017082F04AtanP1 = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5ecc9cd25ec65f1b
  have hBridge3 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge10 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3824294586974104628025 : Int) * (3824294586974104628025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14625229087959437507255982571639723615400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F04AtanP1 * (q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (14625229087959437507255982571639723615400625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14625229087959437507255982571639723615400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14625229087959437507255982571639723615400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F04AtanP1 * (q11EdgeS004G017082F04AtanDown ^ 2)) = q11EdgeS004G017082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04AtanDown ^ 2) 1 q11EdgeS004G017082F04AtanP1 q11EdgeS004G017082F04AtanP2 q11EdgeS004G017082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d60fe806bb805dde : q11EdgeS004G017082F04AtanP3 = N3.frac (55931184434339497987111527744125974306315952295209883976977515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanP3_exact : (q11EdgeS004G017082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G017082F04AtanP3 = N3.frac (55931184434339497987111527744125974306315952295209883976977515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d60fe806bb805dde
  have hBridge2 : q11EdgeS004G017082F04AtanP2 = N3.frac (14625229087959437507255982571639723615400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5335ed6482083c9a
  have hBridge3 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge10 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14625229087959437507255982571639723615400625 : Int) * (3824294586974104628025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (55931184434339497987111527744125974306315952295209883976977515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F04AtanP2 * (q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (55931184434339497987111527744125974306315952295209883976977515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55931184434339497987111527744125974306315952295209883976977515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (55931184434339497987111527744125974306315952295209883976977515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F04AtanP2 * (q11EdgeS004G017082F04AtanDown ^ 2)) = q11EdgeS004G017082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04AtanDown ^ 2) 2 q11EdgeS004G017082F04AtanP2 q11EdgeS004G017082F04AtanP3 q11EdgeS004G017082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6cbe5c63f5568628 : q11EdgeS004G017082F04AtanP4 = N3.frac (213897325875294840246478460053350267819000501548400041145492330669114996771679250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanP4_exact : (q11EdgeS004G017082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G017082F04AtanP4 = N3.frac (213897325875294840246478460053350267819000501548400041145492330669114996771679250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6cbe5c63f5568628
  have hBridge2 : q11EdgeS004G017082F04AtanP3 = N3.frac (55931184434339497987111527744125974306315952295209883976977515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d60fe806bb805dde
  have hBridge3 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge10 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55931184434339497987111527744125974306315952295209883976977515625 : Int) * (3824294586974104628025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (213897325875294840246478460053350267819000501548400041145492330669114996771679250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F04AtanP3 * (q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (213897325875294840246478460053350267819000501548400041145492330669114996771679250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213897325875294840246478460053350267819000501548400041145492330669114996771679250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (213897325875294840246478460053350267819000501548400041145492330669114996771679250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F04AtanP3 * (q11EdgeS004G017082F04AtanDown ^ 2)) = q11EdgeS004G017082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04AtanDown ^ 2) 3 q11EdgeS004G017082F04AtanP3 q11EdgeS004G017082F04AtanP4 q11EdgeS004G017082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7561d660c2e9fa9a : q11EdgeS004G017082F04AtanP5 = N3.frac (818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanP5_exact : (q11EdgeS004G017082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G017082F04AtanP5 = N3.frac (818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7561d660c2e9fa9a
  have hBridge2 : q11EdgeS004G017082F04AtanP4 = N3.frac (213897325875294840246478460053350267819000501548400041145492330669114996771679250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6cbe5c63f5568628
  have hBridge3 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge10 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213897325875294840246478460053350267819000501548400041145492330669114996771679250390625 : Int) * (3824294586974104628025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F04AtanP4 * (q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F04AtanP4 * (q11EdgeS004G017082F04AtanDown ^ 2)) = q11EdgeS004G017082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04AtanDown ^ 2) 4 q11EdgeS004G017082F04AtanP4 q11EdgeS004G017082F04AtanP5 q11EdgeS004G017082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0468f2ab02e2faa : q11EdgeS004G017082F04AtanP6 = N3.frac (3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanP6_exact : (q11EdgeS004G017082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G017082F04AtanP6 = N3.frac (3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d0468f2ab02e2faa
  have hBridge2 : q11EdgeS004G017082F04AtanP5 = N3.frac (818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7561d660c2e9fa9a
  have hBridge3 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61840881195 : Int) * (61840881195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3824294586974104628025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F04AtanDown ^ 2) = (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanDown) := pow_two q11EdgeS004G017082F04AtanDown
  have hBridge10 : (q11EdgeS004G017082F04AtanDown ^ 2) = N3.frac (3824294586974104628025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (818006385513126143765638768243142400028297230291692505902976217096342741237268998683631264712620601572265625 : Int) * (3824294586974104628025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F04AtanP5 * (q11EdgeS004G017082F04AtanDown ^ 2)) = N3.frac (3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F04AtanP5 * (q11EdgeS004G017082F04AtanDown ^ 2)) = q11EdgeS004G017082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F04AtanDown ^ 2) 5 q11EdgeS004G017082F04AtanP5 q11EdgeS004G017082F04AtanP6 q11EdgeS004G017082F04AtanP5_exact hBridge19
def q11EdgeS004G017082F04AtanSeries : QI := ⟨((46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Rat) / (1001 * 2 ^ 507)), ((46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G017082F04AtanShifted : QI := ⟨((46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Rat) / (1001 * 2 ^ 507)), ((46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G017082F04AtanPositive : QI := ⟨((58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969 : Rat) / (95462799072265625 * 2 ^ 507)), ((58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G017082F04AtanValue : QI := ⟨((400986202231 : Rat) / 274877906944), ((801972404463 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_83ead265933b15ff : q11EdgeS004G017082F04AtanSeries.lo = N3.frac (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe077a0c55b9bd05 : q11EdgeS004G017082F04AtanSeries.hi = N3.frac (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanSeries_exact : atser q11EdgeS004G017082F04AtanRatio = q11EdgeS004G017082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082F04AtanRatio q11EdgeS004G017082F04AtanDown q11EdgeS004G017082F04AtanUp q11EdgeS004G017082F04AtanH0 q11EdgeS004G017082F04AtanP6 q11EdgeS004G017082F04AtanSeries
    q11EdgeS004G017082F04AtanDown_exact q11EdgeS004G017082F04AtanUp_exact q11EdgeS004G017082F04AtanH0_exact q11EdgeS004G017082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F04AtanDown = N3.frac (61840881195) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082F04AtanUp = N3.frac (123681762391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082F04AtanH0 = N3.frac (193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_008aaeb97e42c2b0
  have hBridge7 : q11EdgeS004G017082F04AtanP6 = N3.frac (3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d0468f2ab02e2faa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (61840881195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61840881195 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G017082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (61840881195 : Int) * (193360257148319447820883683776398051605914450636355880382850678589213576034947558795988909093517929188621598808728312273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (11957568690143872466599269528330180854390834501136576146495499930060686964058291151558027369789897403555971037741521088307453406235 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanH0) = N3.frac (11957568690143872466599269528330180854390834501136576146495499930060686964058291151558027369789897403555971037741521088307453406235) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61840881195 : Int) * (3128297392228100949420328485251688437171268754939985074088951879038602950409141364632290918690390660234026117058909786797119140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (193456667375406307153569237974323974316263652941659186321808146013698255875028187772185677563409853807670020001567202941543424343651123046875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanP6) = N3.frac (193456667375406307153569237974323974316263652941659186321808146013698255875028187772185677563409853807670020001567202941543424343651123046875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (193456667375406307153569237974323974316263652941659186321808146013698255875028187772185677563409853807670020001567202941543424343651123046875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (193456667375406307153569237974323974316263652941659186321808146013698255875028187772185677563409853807670020001567202941543424343651123046875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanP6) / (13 : Rat)) = N3.frac (193456667375406307153569237974323974316263652941659186321808146013698255875028187772185677563409853807670020001567202941543424343651123046875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((11957568690143872466599269528330180854390834501136576146495499930060686964058291151558027369789897403555971037741521088307453406235 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (193456667375406307153569237974323974316263652941659186321808146013698255875028187772185677563409853807670020001567202941543424343651123046875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanH0) - ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanP6) / (13 : Rat))) = N3.frac (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((11957568690143872466599269528330180854390834501136576146495499930060686964058291151558027369789897403555971037741521088307453406235 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (193456667375406307153569237974323974316263652941659186321808146013698255875028187772185677563409853807670020001567202941543424343651123046875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46981393970338724844737389962074769936780842671296902187052178372872298496418190507557351885172830630581474780343103164783403672235686367252214465071683295 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanH0) + ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanP6) / (13 : Rat))) = N3.frac (46981393970338724844737389962074769936780842671296902187052178372872298496418190507557351885172830630581474780343103164783403672235686367252214465071683295) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((123681762391 : Int) * 549755813888 - (61840881195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G017082F04AtanUp - q11EdgeS004G017082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((46981393970338724844737389962074769936780842671296902187052178372872298496418190507557351885172830630581474780343103164783403672235686367252214465071683295 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanH0) + ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F04AtanUp - q11EdgeS004G017082F04AtanDown)) = N3.frac (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G017082F04AtanSeries.lo = N3.frac (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83ead265933b15ff
  have hBridge52 : q11EdgeS004G017082F04AtanSeries.hi = N3.frac (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe077a0c55b9bd05
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanH0) - ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanP6) / (13 : Rat))) = q11EdgeS004G017082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanH0) + ((q11EdgeS004G017082F04AtanDown * q11EdgeS004G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F04AtanUp - q11EdgeS004G017082F04AtanDown)) = q11EdgeS004G017082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6b2ff097c177d19f : q11EdgeS004G017082F04AtanShifted.lo = N3.frac (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ccd19457cd9a701 : q11EdgeS004G017082F04AtanShifted.hi = N3.frac (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanShifted_exact : atanS q11EdgeS004G017082F04AtanReduced = q11EdgeS004G017082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082F04AtanReduced q11EdgeS004G017082F04AtanRatio q11EdgeS004G017082F04AtanIndex q11EdgeS004G017082F04AtanSeries q11EdgeS004G017082F04AtanShifted
    q11EdgeS004G017082F04AtanIndex_exact q11EdgeS004G017082F04AtanRatio_exact q11EdgeS004G017082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F04AtanSeries.lo = N3.frac (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83ead265933b15ff
  have hBridge5 : q11EdgeS004G017082F04AtanSeries.hi = N3.frac (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe077a0c55b9bd05
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G017082F04AtanSeries.lo) = N3.frac (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G017082F04AtanSeries.hi) = N3.frac (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G017082F04AtanShifted.lo = N3.frac (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b2ff097c177d19f
  have hBridge17 : q11EdgeS004G017082F04AtanShifted.hi = N3.frac (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ccd19457cd9a701
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G017082F04AtanSeries.lo) = q11EdgeS004G017082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G017082F04AtanSeries.hi) = q11EdgeS004G017082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G017082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dd6a1870e7109fa1 : q11EdgeS004G017082F04AtanPositive.lo = N3.frac (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82501ec5093f8913 : q11EdgeS004G017082F04AtanPositive.hi = N3.frac (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F04AtanPositive_exact : atanP q11EdgeS004G017082F04AtanMagnitude = q11EdgeS004G017082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082F04AtanMagnitude q11EdgeS004G017082F04AtanReduced q11EdgeS004G017082F04AtanShifted q11EdgeS004G017082F04AtanPositive
    q11EdgeS004G017082F04AtanReduced_exact q11EdgeS004G017082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F04AtanMagnitude = N3.frac (2342556236343350455061) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (1 : Int) * 263509249462500000000 < (2342556236343350455061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2079046986880850455060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082F04AtanShifted.lo = N3.frac (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b2ff097c177d19f
  have hBridge24 : q11EdgeS004G017082F04AtanShifted.hi = N3.frac (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ccd19457cd9a701
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (46981393970720178738641968602652526141251418778725411310685923016672349291899757537654835452768097526231689070276084946772237660213999773460096248957376223 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F04AtanShifted.hi) = N3.frac (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (46981393970308932517961577390773120274132796779252197584499162858178740041932080976152597544255914036236709662856721981703162322982688679903292192122464545 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F04AtanShifted.lo) = N3.frac (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082F04AtanPositive.lo = N3.frac (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd6a1870e7109fa1
  have hBridge46 : q11EdgeS004G017082F04AtanPositive.hi = N3.frac (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82501ec5093f8913
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F04AtanShifted.hi) = q11EdgeS004G017082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F04AtanShifted.lo) = q11EdgeS004G017082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082F04AtanValue_exact : atanI q11EdgeS004G017082F04AtanArgument = q11EdgeS004G017082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082F04AtanArgument q11EdgeS004G017082F04AtanMagnitude q11EdgeS004G017082F04AtanPositive q11EdgeS004G017082F04AtanValue
    q11EdgeS004G017082F04AtanMagnitude_exact q11EdgeS004G017082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F04AtanArgument = N3.frac (2342556236343350455061) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (0 : Int) * 263509249462500000000 ≤ (2342556236343350455061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2342556236343350455061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F04AtanPositive.lo = N3.frac (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd6a1870e7109fa1
  have hBridge10 : q11EdgeS004G017082F04AtanPositive.hi = N3.frac (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82501ec5093f8913
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1603944808924 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6398665594586077876089250015919463153757669256456378883072228180947998553207227950392412309429141857433349325362221201123255892523508898652889001866931749133473697234944 rfl
  have hInt13 : (58348750397887819135722078231278199828494093485493601661503039131992539806834176436836556366139075854031287996747394430881802667149071359243156638525952653818471055045969 : Int) * 1099511627776 < ((1603944808924 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33599674230902667386156878969974418088537969025881363478655978111339964461942664987085045727902768070643281177710137576711539930260076043319545765185868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS004G017082F04AtanPositive.lo) = N3.frac (1603944808924) 1099511627776 := root129_rdn_cert (1603944808924 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1603944808926 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9522617698606720801912800072303446479599674124694010050793862051794130878065715979115804454184615050441025173349691951046301038126952546259812536471303023354471207927807 rfl
  have hInt17 : (58348750397927038631760272522480934794268998866395782032507413609271310089265040040767920908512816450500728224195574649035395671619018332800452342420421695280957740599983 : Int) * 1099511627776 ≤ (1603944808926 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30475722126882024460333328913590434762695964157643732310934344240493832137084176958361653583147294877635605329722666826788494784656632395712622230581496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS004G017082F04AtanPositive.hi) = N3.frac (1603944808926) 1099511627776 := root129_rup_cert (1603944808926 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082F04AtanValue.lo = N3.frac (400986202231) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G017082F04AtanValue.hi = N3.frac (801972404463) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603944808924 : Int) * 274877906944 = (400986202231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082F04AtanPositive.lo) = q11EdgeS004G017082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603944808926 : Int) * 549755813888 = (801972404463 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082F04AtanPositive.hi) = q11EdgeS004G017082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082F04 : EV := ⟨⟨((479767601135 : Rat) / 68719476736), ((7676281622275 : Rat) / 1099511627776)⟩, ⟨((2081958462679 : Rat) / 1099511627776), ((1040979231651 : Rat) / 549755813888)⟩, ⟨((400986202231 : Rat) / 274877906944), ((801972404463 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G017082F04AtU_exact : edge q11EdgeS004G017082F04U q11EdgeS004G017082Y = q11EdgeS004G017082F04 := by
  refine q11Edge082_exact q11EdgeS004G017082F04U q11EdgeS004G017082Y q11EdgeS004G017082F04LogArgument q11EdgeS004G017082F04AtanArgument q11EdgeS004G017082F04LogValue q11EdgeS004G017082F04AtanValue q11EdgeS004G017082F04
    q11EdgeS004G017082F04LogArgument_exact q11EdgeS004G017082F04AtanArgument_exact q11EdgeS004G017082F04LogValue_exact q11EdgeS004G017082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F04U = N3.frac (2342556236343350455061) (354871197835153445000) := rfl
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
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (2342556236343350455061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2342556236343350455061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082F04LogValue.lo = N3.frac (2081958462679) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G017082F04LogValue.hi = N3.frac (1040979231651) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2081958462679 : Int) * (1099511627776 : Int) = (2081958462679 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.lo) = N3.frac (2081958462679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1040979231651 : Int) * (549755813888 : Int) = (1040979231651 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.hi) = N3.frac (1040979231651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082F04AtanValue.lo = N3.frac (400986202231) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G017082F04AtanValue.hi = N3.frac (801972404463) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2081958462679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (982446834903 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.lo) - (1 : Rat)) = N3.frac (982446834903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2342556236343350455061 : Int) * (982446834903 : Int) * (390185008382548491626684088320000 : Int) = (2301436959977808672945184187794083 : Int) * 354871197835153445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.lo) - (1 : Rat))) = N3.frac (2301436959977808672945184187794083) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (609664075597732018166693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (400986202231 : Int) * (609664075597732018166693888 : Int) = (660397332466931581567734375 : Int) * 70974239567030689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082F04AtanValue.lo) = N3.frac (660397332466931581567734375) (609664075597732018166693888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (609664075597732018166693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2301436959977808672945184187794083 : Int) * 609664075597732018166693888 + (660397332466931581567734375 : Int) * 390185008382548491626684088320000) * (390185008382548491626684088320000 : Int) = (2724091252756644885148534187794083 : Int) * 390185008382548491626684088320000 * 609664075597732018166693888 := rfl
  have hBridge57 : ((q11EdgeS004G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F04AtanValue.lo)) = N3.frac (2724091252756644885148534187794083) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1040979231651 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (491223417763 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.hi) - (1 : Rat)) = N3.frac (491223417763) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2342556236343350455061 : Int) * (491223417763 : Int) * (195092504191274245813342044160000 : Int) = (1150718480718610604093545760648543 : Int) * 354871197835153445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.hi) - (1 : Rat))) = N3.frac (1150718480718610604093545760648543) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (801972404463 : Int) * (1219328151195464036333387776 : Int) = (1320794664935510095944609375 : Int) * 70974239567030689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082F04AtanValue.hi) = N3.frac (1320794664935510095944609375) (1219328151195464036333387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1150718480718610604093545760648543 : Int) * 1219328151195464036333387776 + (1320794664935510095944609375 : Int) * 195092504191274245813342044160000) * (195092504191274245813342044160000 : Int) = (1362045627108292219444683260648543 : Int) * 195092504191274245813342044160000 * 1219328151195464036333387776 := rfl
  have hBridge77 : ((q11EdgeS004G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F04AtanValue.hi)) = N3.frac (1362045627108292219444683260648543) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (390185008382548491626684088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7676281618160 : Int) * 390185008382548491626684088320000 ≤ (2724091252756644885148534187794083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259165261299648237684314140049408 rfl
  have hInt80 : (2724091252756644885148534187794083 : Int) * 1099511627776 < ((7676281618160 : Int)+1) * 390185008382548491626684088320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131019747082900253942369948270591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F04AtanValue.lo))) = N3.frac (7676281618160) 1099511627776 := root129_rdn_cert (7676281618160 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (195092504191274245813342044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7676281622275 : Int)-1) * 195092504191274245813342044160000 < (1362045627108292219444683260648543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129277981822371366242651752890367 rfl
  have hInt84 : (1362045627108292219444683260648543 : Int) * 1099511627776 ≤ (7676281622275 : Int) * 195092504191274245813342044160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65814522368902879570690291269632 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F04AtanValue.hi))) = N3.frac (7676281622275) 1099511627776 := root129_rup_cert (7676281622275 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082F04.g.lo = N3.frac (479767601135) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7676281618160 : Int) * 68719476736 = (479767601135 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F04AtanValue.lo))) = q11EdgeS004G017082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082F04.g.hi = N3.frac (7676281622275) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7676281622275 : Int) * 1099511627776 = (7676281622275 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F04AtanValue.hi))) = q11EdgeS004G017082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082F04.l.lo = N3.frac (2081958462679) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2081958462679 : Int) * 1099511627776 = (2081958462679 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.lo) = q11EdgeS004G017082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082F04.l.hi = N3.frac (1040979231651) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1040979231651 : Int) * 549755813888 = (1040979231651 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F04LogValue.hi) = q11EdgeS004G017082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082F04.a.lo = N3.frac (400986202231) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (400986202231 : Int) * 274877906944 = (400986202231 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G017082F04AtanValue.lo = q11EdgeS004G017082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082F04.a.hi = N3.frac (801972404463) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (801972404463 : Int) * 549755813888 = (801972404463 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G017082F04AtanValue.hi = q11EdgeS004G017082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082F04_exact : edge (q11EdgeS004G017082X + frequencyEdge 4) q11EdgeS004G017082Y = q11EdgeS004G017082F04 := by
  rw [q11EdgeS004G017082F04U_exact]
  exact q11EdgeS004G017082F04AtU_exact

end Li2Lean.P0.Q11Data
end
