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
def q11EdgeS004G017082P08U : Rat := ((302046848791218146311 : Rat) / 354871197835153445000)
def q11EdgeS004G017082P08LogArgument : Rat := ((160669423416995055512213160507815002908721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082P08AtanArgument : Rat := ((302046848791218146311 : Rat) / 263509249462500000000)
theorem q11EdgeS004G017082P08U_exact : q11EdgeS004G017082X - pinnedEdge 8 = q11EdgeS004G017082P08U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (40 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (302046848791218146311 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 8) = N3.frac (302046848791218146311) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P08U = N3.frac (302046848791218146311) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (302046848791218146311 : Int) * 354871197835153445000 = (302046848791218146311 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 8) = q11EdgeS004G017082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P08LogArgument_exact : q11EdgeS004G017082P08U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P08LogArgument := by
  have hBridge1 : q11EdgeS004G017082P08U = N3.frac (302046848791218146311) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302046848791218146311 : Int) * (302046848791218146311 : Int) * (125933567052956615109128606695368025000000 : Int) = (91232298864704998973306910507815002908721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082P08U * q11EdgeS004G017082P08U) = N3.frac (91232298864704998973306910507815002908721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08U ^ 2) = (q11EdgeS004G017082P08U * q11EdgeS004G017082P08U) := pow_two q11EdgeS004G017082P08U
  have hBridge8 : (q11EdgeS004G017082P08U ^ 2) = N3.frac (91232298864704998973306910507815002908721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((91232298864704998973306910507815002908721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (160669423416995055512213160507815002908721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P08U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P08LogArgument = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160669423416995055512213160507815002908721 : Int) * 125933567052956615109128606695368025000000 = (160669423416995055512213160507815002908721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082P08U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P08AtanArgument_exact : q11EdgeS004G017082P08U / q11EdgeS004G017082Y = q11EdgeS004G017082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P08U = N3.frac (302046848791218146311) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (302046848791218146311 : Int) * 70974239567030689 * (263509249462500000000 : Int) = (302046848791218146311 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P08U / q11EdgeS004G017082Y) = N3.frac (302046848791218146311) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P08AtanArgument = N3.frac (302046848791218146311) (263509249462500000000) := rfl
  have hInt10 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302046848791218146311 : Int) * 263509249462500000000 = (302046848791218146311 : Int) * 263509249462500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082P08U / q11EdgeS004G017082Y) = q11EdgeS004G017082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P08LogK : Int := 0
def q11EdgeS004G017082P08LogDown : Rat := ((1402786432633 : Rat) / 1099511627776)
def q11EdgeS004G017082P08LogUp : Rat := ((701393216317 : Rat) / 549755813888)
def q11EdgeS004G017082P08LogY : Rat := ((303274804857 : Rat) / 2502298060409)
theorem q11EdgeS004G017082P08LogK_exact : logRed q11EdgeS004G017082P08LogArgument = q11EdgeS004G017082P08LogK := by
  have hBridge1 : q11EdgeS004G017082P08LogArgument = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (45138290082225906552772017448215824641681 : Int) * 160669423416995055512213160507815002908721 + (-57588641465945320355138527891676772938343 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P08LogArgument.num = (160669423416995055512213160507815002908721 : Int) ∧ q11EdgeS004G017082P08LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (45138290082225906552772017448215824641681) (-57588641465945320355138527891676772938343) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 160669423416995055512213160507815002908721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (160669423416995055512213160507815002908721 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 160669423416995055512213160507815002908721 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160669423416995055512213160507815002908721 : Int) * 1 * (125933567052956615109128606695368025000000 : Int) = (160669423416995055512213160507815002908721 : Int) * 125933567052956615109128606695368025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P08LogArgument / pow2z (0 : Int)) = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (160669423416995055512213160507815002908721 : Int) * 3 ≤ (4 : Int) * 125933567052956615109128606695368025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21725997960841293899874945258027091273837 rfl
  have hBridge42 : (q11EdgeS004G017082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt45 : (2 : Int) * 125933567052956615109128606695368025000000 ≤ (160669423416995055512213160507815002908721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230141136145071936318382268132708958726163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 160669423416995055512213160507815002908721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G017082P08LogDown_exact : rdn (q11EdgeS004G017082P08LogArgument / pow2z q11EdgeS004G017082P08LogK) = q11EdgeS004G017082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogArgument = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160669423416995055512213160507815002908721 : Int) * 1 * (125933567052956615109128606695368025000000 : Int) = (160669423416995055512213160507815002908721 : Int) * 125933567052956615109128606695368025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P08LogArgument / pow2z q11EdgeS004G017082P08LogK) = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125933567052956615109128606695368025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1402786432633 : Int) * 125933567052956615109128606695368025000000 ≤ (160669423416995055512213160507815002908721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85892404523627378832201862437241631234496 rfl
  have hInt18 : (160669423416995055512213160507815002908721 : Int) * 1099511627776 < ((1402786432633 : Int)+1) * 125933567052956615109128606695368025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40041162529329236276926744258126393765503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P08LogArgument / pow2z q11EdgeS004G017082P08LogK)) = N3.frac (1402786432633) 1099511627776 := root129_rdn_cert (1402786432633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P08LogDown = N3.frac (1402786432633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1402786432633 : Int) * 1099511627776 = (1402786432633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P08LogArgument / pow2z q11EdgeS004G017082P08LogK)) = q11EdgeS004G017082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P08LogUp_exact : rup (q11EdgeS004G017082P08LogArgument / pow2z q11EdgeS004G017082P08LogK) = q11EdgeS004G017082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogArgument = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160669423416995055512213160507815002908721 : Int) * 1 * (125933567052956615109128606695368025000000 : Int) = (160669423416995055512213160507815002908721 : Int) * 125933567052956615109128606695368025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P08LogArgument / pow2z q11EdgeS004G017082P08LogK) = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125933567052956615109128606695368025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1402786432634 : Int)-1) * 125933567052956615109128606695368025000000 < (160669423416995055512213160507815002908721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85892404523627378832201862437241631234495 rfl
  have hInt18 : (160669423416995055512213160507815002908721 : Int) * 1099511627776 ≤ (1402786432634 : Int) * 125933567052956615109128606695368025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40041162529329236276926744258126393765504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P08LogArgument / pow2z q11EdgeS004G017082P08LogK)) = N3.frac (1402786432634) 1099511627776 := root129_rup_cert (1402786432634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P08LogUp = N3.frac (701393216317) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1402786432634 : Int) * 549755813888 = (701393216317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P08LogArgument / pow2z q11EdgeS004G017082P08LogK)) = q11EdgeS004G017082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P08LogY_exact : logCoordinate q11EdgeS004G017082P08LogDown = q11EdgeS004G017082P08LogY := by
  have hBridge1 : q11EdgeS004G017082P08LogDown = N3.frac (1402786432633) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1402786432633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (303274804857 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P08LogDown - (1 : Rat)) = N3.frac (303274804857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1402786432633 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2502298060409 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P08LogDown + (1 : Rat)) = N3.frac (2502298060409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (303274804857 : Int) * 1099511627776 * (2502298060409 : Int) = (303274804857 : Int) * 1099511627776 * (2502298060409 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P08LogDown - (1 : Rat)) / (q11EdgeS004G017082P08LogDown + (1 : Rat))) = N3.frac (303274804857) (2502298060409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P08LogDown = ((q11EdgeS004G017082P08LogDown - (1 : Rat)) / (q11EdgeS004G017082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P08LogDown = N3.frac (303274804857) (2502298060409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt23 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303274804857 : Int) * 2502298060409 = (303274804857 : Int) * 2502298060409 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P08LogDown = q11EdgeS004G017082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P08LogH0 : Rat := ((531977425105739371430429244030977066644919819704566966695559502198229045477957905761234918975001120207437188190517646740890196 : Rat) / 529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055)
def q11EdgeS004G017082P08LogH1 : Rat := ((85295502966042965514620824453583249445943092371660760988064690417146087970589453906881465083041552727 : Rat) / 253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965)
def q11EdgeS004G017082P08LogH2 : Rat := ((2729053322749363157745728109142605179160465802908939726636284771074746006176 : Rat) / 13501963362242627682641604556507152408941660233253089434690609377288905897255)
def q11EdgeS004G017082P08LogH3 : Rat := ((62322285558802590215306608491914522576224240841905 : Rat) / 431269596312659106577782084797024243475493792822571)
def q11EdgeS004G017082P08LogH4 : Rat := ((69704231879742540422834132 : Rat) / 619888062729537697911480819)
def q11EdgeS004G017082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P08LogP1 : Rat := ((91975607261051430790449 : Rat) / 6261495583126643413247281)
def q11EdgeS004G017082P08LogP2 : Rat := ((8459512331039176678487922672826584208949621601 : Rat) / 39206326937514464234343825890638567588681253892961)
def q11EdgeS004G017082P08LogP3 : Rat := ((778068783779681013591394050501796106159658217747104985279958874888849 : Rat) / 245490242949865957866210991936493680162575640604601626085283806859798289041)
def q11EdgeS004G017082P08LogP4 : Rat := ((71563348879003884750513943382839281543560930396332969885779095780382547446826335201085803201 : Rat) / 1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521)
def q11EdgeS004G017082P08LogP5 : Rat := ((6582082470780866472306602152336876155601141454828590908276635417992392824448182842249801821193734318682699484427249 : Rat) / 9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401)
def q11EdgeS004G017082P08LogP6 : Rat := ((605391032292392004354427339249649665372142162065834636477475589805968417722986122423516775697016040670314976171743789253560207182104544801 : Rat) / 60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681)
theorem q11EdgeS004G017082P08LogH6_exact : hsum (q11EdgeS004G017082P08LogY ^ 2) 6 0 = q11EdgeS004G017082P08LogH6 := by
  have hBridge1 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt2 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge6 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge8 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P08LogH5_exact : hsum (q11EdgeS004G017082P08LogY ^ 2) 5 1 = q11EdgeS004G017082P08LogH5 := by
  have hBridge1 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt2 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge6 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge8 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91975607261051430790449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6261495583126643413247281 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH6)) = q11EdgeS004G017082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 5 0 q11EdgeS004G017082P08LogH6 q11EdgeS004G017082P08LogH5 q11EdgeS004G017082P08LogH6_exact hBridge32
theorem q11EdgeS004G017082P08LogH4_exact : hsum (q11EdgeS004G017082P08LogY ^ 2) 4 2 = q11EdgeS004G017082P08LogH4 := by
  have hBridge1 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt2 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge6 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge8 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogH4 = N3.frac (69704231879742540422834132) (619888062729537697911480819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68876451414393077545720091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91975607261051430790449 : Int) * (1 : Int) * (68876451414393077545720091 : Int) = (91975607261051430790449 : Int) * 6261495583126643413247281 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH5) = N3.frac (91975607261051430790449) (68876451414393077545720091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68876451414393077545720091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (619888062729537697911480819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68876451414393077545720091 + (91975607261051430790449 : Int) * 9) * (619888062729537697911480819 : Int) = (69704231879742540422834132 : Int) * 9 * 68876451414393077545720091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH5)) = N3.frac (69704231879742540422834132) (619888062729537697911480819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (619888062729537697911480819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (619888062729537697911480819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69704231879742540422834132 : Int) * 619888062729537697911480819 = (69704231879742540422834132 : Int) * 619888062729537697911480819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH5)) = q11EdgeS004G017082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 4 1 q11EdgeS004G017082P08LogH5 q11EdgeS004G017082P08LogH4 q11EdgeS004G017082P08LogH5_exact hBridge32
theorem q11EdgeS004G017082P08LogH3_exact : hsum (q11EdgeS004G017082P08LogY ^ 2) 3 3 = q11EdgeS004G017082P08LogH3 := by
  have hBridge1 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt2 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge6 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge8 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogH3 = N3.frac (62322285558802590215306608491914522576224240841905) (431269596312659106577782084797024243475493792822571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P08LogH4 = N3.frac (69704231879742540422834132) (619888062729537697911480819) := rfl
  have hInt19 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (619888062729537697911480819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (431269596312659106577782084797024243475493792822571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91975607261051430790449 : Int) * (69704231879742540422834132 : Int) * (431269596312659106577782084797024243475493792822571 : Int) = (712343228422717847052024949482487794010841867252 : Int) * 6261495583126643413247281 * 619888062729537697911480819 := rfl
  have hBridge23 : ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH4) = N3.frac (712343228422717847052024949482487794010841867252) (431269596312659106577782084797024243475493792822571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (431269596312659106577782084797024243475493792822571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (431269596312659106577782084797024243475493792822571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 431269596312659106577782084797024243475493792822571 + (712343228422717847052024949482487794010841867252 : Int) * 7) * (431269596312659106577782084797024243475493792822571 : Int) = (62322285558802590215306608491914522576224240841905 : Int) * 7 * 431269596312659106577782084797024243475493792822571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH4)) = N3.frac (62322285558802590215306608491914522576224240841905) (431269596312659106577782084797024243475493792822571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (431269596312659106577782084797024243475493792822571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431269596312659106577782084797024243475493792822571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62322285558802590215306608491914522576224240841905 : Int) * 431269596312659106577782084797024243475493792822571 = (62322285558802590215306608491914522576224240841905 : Int) * 431269596312659106577782084797024243475493792822571 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH4)) = q11EdgeS004G017082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 3 2 q11EdgeS004G017082P08LogH4 q11EdgeS004G017082P08LogH3 q11EdgeS004G017082P08LogH4_exact hBridge32
theorem q11EdgeS004G017082P08LogH2_exact : hsum (q11EdgeS004G017082P08LogY ^ 2) 2 4 = q11EdgeS004G017082P08LogH2 := by
  have hBridge1 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt2 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge6 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge8 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogH2 = N3.frac (2729053322749363157745728109142605179160465802908939726636284771074746006176) (13501963362242627682641604556507152408941660233253089434690609377288905897255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P08LogH3 = N3.frac (62322285558802590215306608491914522576224240841905) (431269596312659106577782084797024243475493792822571) := rfl
  have hInt19 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (431269596312659106577782084797024243475493792822571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2700392672448525536528320911301430481788332046650617886938121875457781179451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91975607261051430790449 : Int) * (62322285558802590215306608491914522576224240841905 : Int) * (2700392672448525536528320911301430481788332046650617886938121875457781179451 : Int) = (5732130060167524243481439568234939474426751251664367939632579123392965345 : Int) * 6261495583126643413247281 * 431269596312659106577782084797024243475493792822571 := rfl
  have hBridge23 : ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH3) = N3.frac (5732130060167524243481439568234939474426751251664367939632579123392965345) (2700392672448525536528320911301430481788332046650617886938121875457781179451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2700392672448525536528320911301430481788332046650617886938121875457781179451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13501963362242627682641604556507152408941660233253089434690609377288905897255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2700392672448525536528320911301430481788332046650617886938121875457781179451 + (5732130060167524243481439568234939474426751251664367939632579123392965345 : Int) * 5) * (13501963362242627682641604556507152408941660233253089434690609377288905897255 : Int) = (2729053322749363157745728109142605179160465802908939726636284771074746006176 : Int) * 5 * 2700392672448525536528320911301430481788332046650617886938121875457781179451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH3)) = N3.frac (2729053322749363157745728109142605179160465802908939726636284771074746006176) (13501963362242627682641604556507152408941660233253089434690609377288905897255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13501963362242627682641604556507152408941660233253089434690609377288905897255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13501963362242627682641604556507152408941660233253089434690609377288905897255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2729053322749363157745728109142605179160465802908939726636284771074746006176 : Int) * 13501963362242627682641604556507152408941660233253089434690609377288905897255 = (2729053322749363157745728109142605179160465802908939726636284771074746006176 : Int) * 13501963362242627682641604556507152408941660233253089434690609377288905897255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH3)) = q11EdgeS004G017082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 2 3 q11EdgeS004G017082P08LogH3 q11EdgeS004G017082P08LogH2 q11EdgeS004G017082P08LogH3_exact hBridge32
theorem q11EdgeS004G017082P08LogH1_exact : hsum (q11EdgeS004G017082P08LogY ^ 2) 1 5 = q11EdgeS004G017082P08LogH1 := by
  have hBridge1 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt2 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge6 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge8 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogH1 = N3.frac (85295502966042965514620824453583249445943092371660760988064690417146087970589453906881465083041552727) (253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P08LogH2 = N3.frac (2729053322749363157745728109142605179160465802908939726636284771074746006176) (13501963362242627682641604556507152408941660233253089434690609377288905897255) := rfl
  have hInt19 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13501963362242627682641604556507152408941660233253089434690609377288905897255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84542483956219976934908073408598941589319731011518157941080267610415381369654234631954578470494113655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91975607261051430790449 : Int) * (2729053322749363157745728109142605179160465802908939726636284771074746006176 : Int) * (84542483956219976934908073408598941589319731011518157941080267610415381369654234631954578470494113655 : Int) = (251006336607662859904250348328102618874453786714201015661474268910235533645073091642295537515813024 : Int) * 6261495583126643413247281 * 13501963362242627682641604556507152408941660233253089434690609377288905897255 := rfl
  have hBridge23 : ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH2) = N3.frac (251006336607662859904250348328102618874453786714201015661474268910235533645073091642295537515813024) (84542483956219976934908073408598941589319731011518157941080267610415381369654234631954578470494113655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84542483956219976934908073408598941589319731011518157941080267610415381369654234631954578470494113655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84542483956219976934908073408598941589319731011518157941080267610415381369654234631954578470494113655 + (251006336607662859904250348328102618874453786714201015661474268910235533645073091642295537515813024 : Int) * 3) * (253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965 : Int) = (85295502966042965514620824453583249445943092371660760988064690417146087970589453906881465083041552727 : Int) * 3 * 84542483956219976934908073408598941589319731011518157941080267610415381369654234631954578470494113655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH2)) = N3.frac (85295502966042965514620824453583249445943092371660760988064690417146087970589453906881465083041552727) (253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85295502966042965514620824453583249445943092371660760988064690417146087970589453906881465083041552727 : Int) * 253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965 = (85295502966042965514620824453583249445943092371660760988064690417146087970589453906881465083041552727 : Int) * 253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH2)) = q11EdgeS004G017082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 1 4 q11EdgeS004G017082P08LogH2 q11EdgeS004G017082P08LogH1 q11EdgeS004G017082P08LogH2_exact hBridge32
theorem q11EdgeS004G017082P08LogH0_exact : hsum (q11EdgeS004G017082P08LogY ^ 2) 0 6 = q11EdgeS004G017082P08LogH0 := by
  have hBridge1 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt2 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge6 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge8 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P08LogH0 = N3.frac (531977425105739371430429244030977066644919819704566966695559502198229045477957905761234918975001120207437188190517646740890196) (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P08LogH1 = N3.frac (85295502966042965514620824453583249445943092371660760988064690417146087970589453906881465083041552727) (253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965) := rfl
  have hInt19 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91975607261051430790449 : Int) * (85295502966042965514620824453583249445943092371660760988064690417146087970589453906881465083041552727 : Int) * (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 : Int) = (2615035227312871743521273438998970290758807189587048664499858069764490625642797476684942401212336256650647857076287307168141 : Int) * 6261495583126643413247281 * 253627451868659930804724220225796824767959193034554473823240802831246144108962703895863735411482340965 := rfl
  have hBridge23 : ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH1) = N3.frac (2615035227312871743521273438998970290758807189587048664499858069764490625642797476684942401212336256650647857076287307168141) (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 + (2615035227312871743521273438998970290758807189587048664499858069764490625642797476684942401212336256650647857076287307168141 : Int) * 1) * (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 : Int) = (531977425105739371430429244030977066644919819704566966695559502198229045477957905761234918975001120207437188190517646740890196 : Int) * 1 * 529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH1)) = N3.frac (531977425105739371430429244030977066644919819704566966695559502198229045477957905761234918975001120207437188190517646740890196) (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (531977425105739371430429244030977066644919819704566966695559502198229045477957905761234918975001120207437188190517646740890196 : Int) * 529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 = (531977425105739371430429244030977066644919819704566966695559502198229045477957905761234918975001120207437188190517646740890196 : Int) * 529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P08LogY ^ 2) * q11EdgeS004G017082P08LogH1)) = q11EdgeS004G017082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 0 5 q11EdgeS004G017082P08LogH1 q11EdgeS004G017082P08LogH0 q11EdgeS004G017082P08LogH1_exact hBridge32
theorem q11EdgeS004G017082P08LogP0_exact : (q11EdgeS004G017082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P08LogP0 := by
  have hBridge1 : q11EdgeS004G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P08LogP1_exact : (q11EdgeS004G017082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P08LogP1 := by
  have hBridge1 : q11EdgeS004G017082P08LogP1 = N3.frac (91975607261051430790449) (6261495583126643413247281) := rfl
  have hBridge2 : q11EdgeS004G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt4 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge8 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge10 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (91975607261051430790449 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 1 * 6261495583126643413247281 := rfl
  have hBridge15 : (q11EdgeS004G017082P08LogP0 * (q11EdgeS004G017082P08LogY ^ 2)) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91975607261051430790449 : Int) * 6261495583126643413247281 = (91975607261051430790449 : Int) * 6261495583126643413247281 := rfl
  have hBridge19 : (q11EdgeS004G017082P08LogP0 * (q11EdgeS004G017082P08LogY ^ 2)) = q11EdgeS004G017082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 0 q11EdgeS004G017082P08LogP0 q11EdgeS004G017082P08LogP1 q11EdgeS004G017082P08LogP0_exact hBridge19
theorem q11EdgeS004G017082P08LogP2_exact : (q11EdgeS004G017082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P08LogP2 := by
  have hBridge1 : q11EdgeS004G017082P08LogP2 = N3.frac (8459512331039176678487922672826584208949621601) (39206326937514464234343825890638567588681253892961) := rfl
  have hBridge2 : q11EdgeS004G017082P08LogP1 = N3.frac (91975607261051430790449) (6261495583126643413247281) := rfl
  have hBridge3 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt4 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge8 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge10 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge9.trans hBridge8
  have hInt11 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39206326937514464234343825890638567588681253892961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91975607261051430790449 : Int) * (91975607261051430790449 : Int) * (39206326937514464234343825890638567588681253892961 : Int) = (8459512331039176678487922672826584208949621601 : Int) * 6261495583126643413247281 * 6261495583126643413247281 := rfl
  have hBridge15 : (q11EdgeS004G017082P08LogP1 * (q11EdgeS004G017082P08LogY ^ 2)) = N3.frac (8459512331039176678487922672826584208949621601) (39206326937514464234343825890638567588681253892961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39206326937514464234343825890638567588681253892961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39206326937514464234343825890638567588681253892961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8459512331039176678487922672826584208949621601 : Int) * 39206326937514464234343825890638567588681253892961 = (8459512331039176678487922672826584208949621601 : Int) * 39206326937514464234343825890638567588681253892961 := rfl
  have hBridge19 : (q11EdgeS004G017082P08LogP1 * (q11EdgeS004G017082P08LogY ^ 2)) = q11EdgeS004G017082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 1 q11EdgeS004G017082P08LogP1 q11EdgeS004G017082P08LogP2 q11EdgeS004G017082P08LogP1_exact hBridge19
theorem q11EdgeS004G017082P08LogP3_exact : (q11EdgeS004G017082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P08LogP3 := by
  have hBridge1 : q11EdgeS004G017082P08LogP3 = N3.frac (778068783779681013591394050501796106159658217747104985279958874888849) (245490242949865957866210991936493680162575640604601626085283806859798289041) := rfl
  have hBridge2 : q11EdgeS004G017082P08LogP2 = N3.frac (8459512331039176678487922672826584208949621601) (39206326937514464234343825890638567588681253892961) := rfl
  have hBridge3 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt4 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge8 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge10 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge9.trans hBridge8
  have hInt11 : (39206326937514464234343825890638567588681253892961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245490242949865957866210991936493680162575640604601626085283806859798289041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8459512331039176678487922672826584208949621601 : Int) * (91975607261051430790449 : Int) * (245490242949865957866210991936493680162575640604601626085283806859798289041 : Int) = (778068783779681013591394050501796106159658217747104985279958874888849 : Int) * 39206326937514464234343825890638567588681253892961 * 6261495583126643413247281 := rfl
  have hBridge15 : (q11EdgeS004G017082P08LogP2 * (q11EdgeS004G017082P08LogY ^ 2)) = N3.frac (778068783779681013591394050501796106159658217747104985279958874888849) (245490242949865957866210991936493680162575640604601626085283806859798289041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245490242949865957866210991936493680162575640604601626085283806859798289041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245490242949865957866210991936493680162575640604601626085283806859798289041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (778068783779681013591394050501796106159658217747104985279958874888849 : Int) * 245490242949865957866210991936493680162575640604601626085283806859798289041 = (778068783779681013591394050501796106159658217747104985279958874888849 : Int) * 245490242949865957866210991936493680162575640604601626085283806859798289041 := rfl
  have hBridge19 : (q11EdgeS004G017082P08LogP2 * (q11EdgeS004G017082P08LogY ^ 2)) = q11EdgeS004G017082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 2 q11EdgeS004G017082P08LogP2 q11EdgeS004G017082P08LogP3 q11EdgeS004G017082P08LogP2_exact hBridge19
theorem q11EdgeS004G017082P08LogP4_exact : (q11EdgeS004G017082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P08LogP4 := by
  have hBridge1 : q11EdgeS004G017082P08LogP4 = N3.frac (71563348879003884750513943382839281543560930396332969885779095780382547446826335201085803201) (1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521) := rfl
  have hBridge2 : q11EdgeS004G017082P08LogP3 = N3.frac (778068783779681013591394050501796106159658217747104985279958874888849) (245490242949865957866210991936493680162575640604601626085283806859798289041) := rfl
  have hBridge3 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt4 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge8 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge10 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge9.trans hBridge8
  have hInt11 : (245490242949865957866210991936493680162575640604601626085283806859798289041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (778068783779681013591394050501796106159658217747104985279958874888849 : Int) * (91975607261051430790449 : Int) * (1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521 : Int) = (71563348879003884750513943382839281543560930396332969885779095780382547446826335201085803201 : Int) * 245490242949865957866210991936493680162575640604601626085283806859798289041 * 6261495583126643413247281 := rfl
  have hBridge15 : (q11EdgeS004G017082P08LogP3 * (q11EdgeS004G017082P08LogY ^ 2)) = N3.frac (71563348879003884750513943382839281543560930396332969885779095780382547446826335201085803201) (1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71563348879003884750513943382839281543560930396332969885779095780382547446826335201085803201 : Int) * 1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521 = (71563348879003884750513943382839281543560930396332969885779095780382547446826335201085803201 : Int) * 1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521 := rfl
  have hBridge19 : (q11EdgeS004G017082P08LogP3 * (q11EdgeS004G017082P08LogY ^ 2)) = q11EdgeS004G017082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 3 q11EdgeS004G017082P08LogP3 q11EdgeS004G017082P08LogP4 q11EdgeS004G017082P08LogP3_exact hBridge19
theorem q11EdgeS004G017082P08LogP5_exact : (q11EdgeS004G017082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P08LogP5 := by
  have hBridge1 : q11EdgeS004G017082P08LogP5 = N3.frac (6582082470780866472306602152336876155601141454828590908276635417992392824448182842249801821193734318682699484427249) (9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401) := rfl
  have hBridge2 : q11EdgeS004G017082P08LogP4 = N3.frac (71563348879003884750513943382839281543560930396332969885779095780382547446826335201085803201) (1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521) := rfl
  have hBridge3 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt4 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge8 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge10 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge9.trans hBridge8
  have hInt11 : (1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71563348879003884750513943382839281543560930396332969885779095780382547446826335201085803201 : Int) * (91975607261051430790449 : Int) * (9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401 : Int) = (6582082470780866472306602152336876155601141454828590908276635417992392824448182842249801821193734318682699484427249 : Int) * 1537136071931272307907419516519980756169449654754875598928732138371188752175531538762810517645347521 * 6261495583126643413247281 := rfl
  have hBridge15 : (q11EdgeS004G017082P08LogP4 * (q11EdgeS004G017082P08LogY ^ 2)) = N3.frac (6582082470780866472306602152336876155601141454828590908276635417992392824448182842249801821193734318682699484427249) (9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6582082470780866472306602152336876155601141454828590908276635417992392824448182842249801821193734318682699484427249 : Int) * 9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401 = (6582082470780866472306602152336876155601141454828590908276635417992392824448182842249801821193734318682699484427249 : Int) * 9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401 := rfl
  have hBridge19 : (q11EdgeS004G017082P08LogP4 * (q11EdgeS004G017082P08LogY ^ 2)) = q11EdgeS004G017082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 4 q11EdgeS004G017082P08LogP4 q11EdgeS004G017082P08LogP5 q11EdgeS004G017082P08LogP4_exact hBridge19
theorem q11EdgeS004G017082P08LogP6_exact : (q11EdgeS004G017082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P08LogP6 := by
  have hBridge1 : q11EdgeS004G017082P08LogP6 = N3.frac (605391032292392004354427339249649665372142162065834636477475589805968417722986122423516775697016040670314976171743789253560207182104544801) (60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681) := rfl
  have hBridge2 : q11EdgeS004G017082P08LogP5 = N3.frac (6582082470780866472306602152336876155601141454828590908276635417992392824448182842249801821193734318682699484427249) (9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401) := rfl
  have hBridge3 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hInt4 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge8 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge10 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge9.trans hBridge8
  have hInt11 : (9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6582082470780866472306602152336876155601141454828590908276635417992392824448182842249801821193734318682699484427249 : Int) * (91975607261051430790449 : Int) * (60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681 : Int) = (605391032292392004354427339249649665372142162065834636477475589805968417722986122423516775697016040670314976171743789253560207182104544801 : Int) * 9624770725062299994307417647126874479166563863908725782382902620517537360951183786991817755887068799105209824244388353340401 * 6261495583126643413247281 := rfl
  have hBridge15 : (q11EdgeS004G017082P08LogP5 * (q11EdgeS004G017082P08LogY ^ 2)) = N3.frac (605391032292392004354427339249649665372142162065834636477475589805968417722986122423516775697016040670314976171743789253560207182104544801) (60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (605391032292392004354427339249649665372142162065834636477475589805968417722986122423516775697016040670314976171743789253560207182104544801 : Int) * 60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681 = (605391032292392004354427339249649665372142162065834636477475589805968417722986122423516775697016040670314976171743789253560207182104544801 : Int) * 60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681 := rfl
  have hBridge19 : (q11EdgeS004G017082P08LogP5 * (q11EdgeS004G017082P08LogY ^ 2)) = q11EdgeS004G017082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08LogY ^ 2) 5 q11EdgeS004G017082P08LogP5 q11EdgeS004G017082P08LogP6 q11EdgeS004G017082P08LogP5_exact hBridge19
def q11EdgeS004G017082P08LogPositive : QI := ⟨((66958735619 : Rat) / 274877906944), ((267834942483 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P08LogPositive_exact : logPos q11EdgeS004G017082P08LogArgument q11EdgeS004G017082P08LogK = q11EdgeS004G017082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P08LogArgument q11EdgeS004G017082P08LogK q11EdgeS004G017082P08LogDown q11EdgeS004G017082P08LogUp q11EdgeS004G017082P08LogY q11EdgeS004G017082P08LogH0 q11EdgeS004G017082P08LogP6 q11EdgeS004G017082P08LogPositive
    q11EdgeS004G017082P08LogDown_exact q11EdgeS004G017082P08LogUp_exact q11EdgeS004G017082P08LogY_exact q11EdgeS004G017082P08LogH0_exact q11EdgeS004G017082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P08LogDown = N3.frac (1402786432633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P08LogUp = N3.frac (701393216317) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G017082P08LogY = N3.frac (303274804857) (2502298060409) := rfl
  have hBridge7 : q11EdgeS004G017082P08LogH0 = N3.frac (531977425105739371430429244030977066644919819704566966695559502198229045477957905761234918975001120207437188190517646740890196) (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055) := rfl
  have hBridge8 : q11EdgeS004G017082P08LogP6 = N3.frac (605391032292392004354427339249649665372142162065834636477475589805968417722986122423516775697016040670314976171743789253560207182104544801) (60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1402786432633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1402786432632 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2502298060409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2502298060408 rfl
  have hInt15 : (0 : Int) * 2502298060409 ≤ (303274804857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303274804857 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G017082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303274804857 : Int) * (531977425105739371430429244030977066644919819704566966695559502198229045477957905761234918975001120207437188190517646740890196 : Int) * (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 : Int) = (161335349787272440461265269935240601949780342031314170216284226157599976298317062164598916087477671192266912608564024253158336234364481972 : Int) * 2502298060409 * 529362389878426499686907970591978096354161012514979918031059644128464554852315108284549976573788783950786540333441359433722055 := rfl
  have hBridge21 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0) = N3.frac (161335349787272440461265269935240601949780342031314170216284226157599976298317062164598916087477671192266912608564024253158336234364481972) (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (161335349787272440461265269935240601949780342031314170216284226157599976298317062164598916087477671192266912608564024253158336234364481972 : Int) * (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 : Int) = (322670699574544880922530539870481203899560684062628340432568452315199952596634124329197832174955342384533825217128048506316672468728963944 : Int) * 1 * 1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) = N3.frac (322670699574544880922530539870481203899560684062628340432568452315199952596634124329197832174955342384533825217128048506316672468728963944) (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (150802142125200143999866683506560442767490530765810764111433242069097311402622899384174970874275431226828059674367723087995010286358819192251334446010080025029529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303274804857 : Int) * (605391032292392004354427339249649665372142162065834636477475589805968417722986122423516775697016040670314976171743789253560207182104544801 : Int) * (150802142125200143999866683506560442767490530765810764111433242069097311402622899384174970874275431226828059674367723087995010286358819192251334446010080025029529 : Int) = (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457 : Int) * 2502298060409 * 60265459383584212630521217980194279738837774726415331292839419605482965040535725261520547732956132014125048588572449364912539034662237929830980699681 := rfl
  have hBridge31 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) = N3.frac (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457) (150802142125200143999866683506560442767490530765810764111433242069097311402622899384174970874275431226828059674367723087995010286358819192251334446010080025029529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2502298060409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (303274804857 : Int) * (303274804857 : Int) * (6261495583126643413247281 : Int) = (91975607261051430790449 : Int) * 2502298060409 * 2502298060409 := rfl
  have hBridge36 : (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) = N3.frac (91975607261051430790449) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G017082P08LogY ^ 2) = (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogY) := pow_two q11EdgeS004G017082P08LogY
  have hBridge38 : (q11EdgeS004G017082P08LogY ^ 2) = N3.frac (91975607261051430790449) (6261495583126643413247281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6261495583126643413247281 - (91975607261051430790449 : Int) * 1) * (6261495583126643413247281 : Int) = (6169519975865591982456832 : Int) * 1 * 6261495583126643413247281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2)) = N3.frac (6169519975865591982456832) (6261495583126643413247281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (150802142125200143999866683506560442767490530765810764111433242069097311402622899384174970874275431226828059674367723087995010286358819192251334446010080025029529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6261495583126643413247281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148586997450242679492389104235502007856783370420019545177278949902035229999374857904099891235563689176621101817465830170553683902765545315573299061332733998399488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6169519975865591982456832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457 : Int) * 6261495583126643413247281 * (148586997450242679492389104235502007856783370420019545177278949902035229999374857904099891235563689176621101817465830170553683902765545315573299061332733998399488 : Int) = (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457 : Int) * 150802142125200143999866683506560442767490530765810764111433242069097311402622899384174970874275431226828059674367723087995010286358819192251334446010080025029529 * (6169519975865591982456832 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))) = N3.frac (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457) (148586997450242679492389104235502007856783370420019545177278949902035229999374857904099891235563689176621101817465830170553683902765545315573299061332733998399488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (148586997450242679492389104235502007856783370420019545177278949902035229999374857904099891235563689176621101817465830170553683902765545315573299061332733998399488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457 : Int) * (74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744 : Int) = (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457 : Int) * 1 * 148586997450242679492389104235502007856783370420019545177278949902035229999374857904099891235563689176621101817465830170553683902765545315573299061332733998399488 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2)))) = N3.frac (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457) (74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G017082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G017082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G017082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G017082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((701393216317 : Int) * 1099511627776 - (1402786432633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G017082P08LogUp - q11EdgeS004G017082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1402786432633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1402786432633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1402786432633 : Int) = (1 : Int) * 1099511627776 * (1402786432633 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G017082P08LogUp - q11EdgeS004G017082P08LogDown) / q11EdgeS004G017082P08LogDown) = N3.frac (1) (1402786432633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((322670699574544880922530539870481203899560684062628340432568452315199952596634124329197832174955342384533825217128048506316672468728963944 : Int) * 74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744 - (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457 : Int) * 1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495) * (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) = (995361663315741915860569963889348210405383648959239766996709001724729111949741204588215349929955392028017506798216452897301653240480731001415259706373658642817569 : Int) * 1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 * 74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) = N3.frac (995361663315741915860569963889348210405383648959239766996709001724729111949741204588215349929955392028017506798216452897301653240480731001415259706373658642817569) (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G017082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((995361663315741915860569963889348210405383648959239766996709001724729111949741204588215349929955392028017506798216452897301653240480731001415259706373658642817569 : Int) * 1 + (0 : Int) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920) * (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) = (995361663315741915860569963889348210405383648959239766996709001724729111949741204588215349929955392028017506798216452897301653240480731001415259706373658642817569 : Int) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) + ((q11EdgeS004G017082P08LogK : Rat) * L2.lo)) = N3.frac (995361663315741915860569963889348210405383648959239766996709001724729111949741204588215349929955392028017506798216452897301653240480731001415259706373658642817569) (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((322670699574544880922530539870481203899560684062628340432568452315199952596634124329197832174955342384533825217128048506316672468728963944 : Int) * 74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744 + (183599847180652970486336045574923239071351764484578067364537943374386050378843676561311162057178379891488549871210202603275205525653245687096088898457 : Int) * 1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495) * (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) = (995361663335937899050441790642845175418625205257088461090012589134828285720923670129888154351699619854307128586280193383134775526841003609237116731954228421647839 : Int) * 1324622481446259483479416860582789202041629215952721823946706353721650640834253684903716213642018061348491907986353761831142912814105620495 * 74293498725121339746194552117751003928391685210009772588639474951017614999687428952049945617781844588310550908732915085276841951382772657786649530666366999199744 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) = N3.frac (995361663335937899050441790642845175418625205257088461090012589134828285720923670129888154351699619854307128586280193383134775526841003609237116731954228421647839) (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1402786432633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((995361663335937899050441790642845175418625205257088461090012589134828285720923670129888154351699619854307128586280193383134775526841003609237116731954228421647839 : Int) * 1402786432633 + (1 : Int) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920) * (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) = (995361663338850774691969112889539036643766489672182596853507020733439011320232417593322681959112842278093325898245937717840455204972885534274563371322324335386079 : Int) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 * 1402786432633 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) + ((q11EdgeS004G017082P08LogUp - q11EdgeS004G017082P08LogDown) / q11EdgeS004G017082P08LogDown)) = N3.frac (995361663338850774691969112889539036643766489672182596853507020733439011320232417593322681959112842278093325898245937717840455204972885534274563371322324335386079) (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G017082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((995361663338850774691969112889539036643766489672182596853507020733439011320232417593322681959112842278093325898245937717840455204972885534274563371322324335386079 : Int) * 1 + (0 : Int) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920) * (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Int) = (995361663338850774691969112889539036643766489672182596853507020733439011320232417593322681959112842278093325898245937717840455204972885534274563371322324335386079 : Int) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) + ((q11EdgeS004G017082P08LogUp - q11EdgeS004G017082P08LogDown) / q11EdgeS004G017082P08LogDown)) + ((q11EdgeS004G017082P08LogK : Rat) * L2.hi)) = N3.frac (995361663338850774691969112889539036643766489672182596853507020733439011320232417593322681959112842278093325898245937717840455204972885534274563371322324335386079) (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (267834942476 : Int) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 ≤ (995361663315741915860569963889348210405383648959239766996709001724729111949741204588215349929955392028017506798216452897301653240480731001415259706373658642817569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2017324165654246001177464409633879972866576348837231167873376641795033934332821113350626130290685941392877013486614190441706030066468680506751041631666787135258624 rfl
  have hInt114 : (995361663315741915860569963889348210405383648959239766996709001724729111949741204588215349929955392028017506798216452897301653240480731001415259706373658642817569 : Int) * 1099511627776 < ((267834942476 : Int)+1) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2068818264227427684863235956842425243194966337713306324501794480510934890649987479012120878687315510964203286493696139248520277259583815671514682554983397820727295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) + ((q11EdgeS004G017082P08LogK : Rat) * L2.lo))) = N3.frac (267834942476) 1099511627776 := root129_rdn_cert (267834942476 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((267834942483 : Int)-1) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 < (995361663338850774691969112889539036643766489672182596853507020733439011320232417593322681959112842278093325898245937717840455204972885534274563371322324335386079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2908928576121675341714240502762736878652015436609809073141161286573172296386272800145553294681279353340325438230053597648023569715623555670746627627014493898276863 rfl
  have hInt118 : (995361663338850774691969112889539036643766489672182596853507020733439011320232417593322681959112842278093325898245937717840455204972885534274563371322324335386079 : Int) * 1099511627776 ≤ (267834942483 : Int) * 4086142429881673686040700366476305216061542686550537492375171122305968824982808592362747008978001452357080299980310329690226307326052496178265724186650184955985920 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1177213853759998344326459863713568337409527249940728419234009835732796528596535792217193714296722099016754861750256732042202737610428940507519096559635691057709056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) + ((q11EdgeS004G017082P08LogUp - q11EdgeS004G017082P08LogDown) / q11EdgeS004G017082P08LogDown)) + ((q11EdgeS004G017082P08LogK : Rat) * L2.hi))) = N3.frac (267834942483) 1099511627776 := root129_rup_cert (267834942483 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G017082P08LogPositive.lo = N3.frac (66958735619) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G017082P08LogPositive.hi = N3.frac (267834942483) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (267834942476 : Int) * 274877906944 = (66958735619 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) + ((q11EdgeS004G017082P08LogK : Rat) * L2.lo))) = q11EdgeS004G017082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (267834942483 : Int) * 1099511627776 = (267834942483 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P08LogY * q11EdgeS004G017082P08LogP6) / ((1 : Rat) - (q11EdgeS004G017082P08LogY ^ 2))))) + ((q11EdgeS004G017082P08LogUp - q11EdgeS004G017082P08LogDown) / q11EdgeS004G017082P08LogDown)) + ((q11EdgeS004G017082P08LogK : Rat) * L2.hi))) = q11EdgeS004G017082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G017082P08LogValue : QI := ⟨((66958735619 : Rat) / 274877906944), ((267834942483 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P08LogValue_exact : logI q11EdgeS004G017082P08LogArgument = q11EdgeS004G017082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P08LogArgument q11EdgeS004G017082P08LogK q11EdgeS004G017082P08LogPositive q11EdgeS004G017082P08LogValue q11EdgeS004G017082P08LogK_exact q11EdgeS004G017082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P08LogArgument = N3.frac (160669423416995055512213160507815002908721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (160669423416995055512213160507815002908721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160669423416995055512213160507815002908720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P08LogPositive.lo = N3.frac (66958735619) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G017082P08LogPositive.hi = N3.frac (267834942483) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082P08LogValue.lo = N3.frac (66958735619) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G017082P08LogValue.hi = N3.frac (267834942483) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (66958735619 : Int) * 274877906944 = (66958735619 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G017082P08LogPositive.lo = q11EdgeS004G017082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (267834942483 : Int) * 1099511627776 = (267834942483 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082P08LogPositive.hi = q11EdgeS004G017082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P08AtanMagnitude : Rat := ((302046848791218146311 : Rat) / 263509249462500000000)
def q11EdgeS004G017082P08AtanReduced : Rat := ((263509249462500000000 : Rat) / 302046848791218146311)
def q11EdgeS004G017082P08AtanRatio : Rat := ((147896451476345561067 : Rat) / 1998715143552372585244)
def q11EdgeS004G017082P08AtanDown : Rat := ((81359201499 : Rat) / 1099511627776)
def q11EdgeS004G017082P08AtanUp : Rat := ((20339800375 : Rat) / 274877906944)
def q11EdgeS004G017082P08AtanIndex : Nat := 3
theorem q11EdgeS004G017082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P08AtanArgument = q11EdgeS004G017082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P08AtanArgument = N3.frac (302046848791218146311) (263509249462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (0 : Int) * 263509249462500000000 ≤ (302046848791218146311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302046848791218146311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P08AtanMagnitude = N3.frac (302046848791218146311) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (302046848791218146311 : Int) * 263509249462500000000 = (302046848791218146311 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082P08AtanArgument = q11EdgeS004G017082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P08AtanMagnitude = q11EdgeS004G017082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P08AtanMagnitude = N3.frac (302046848791218146311) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (1 : Int) * 263509249462500000000 < (302046848791218146311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38537599328718146310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263509249462500000000 * (302046848791218146311 : Int) = (263509249462500000000 : Int) * 1 * (302046848791218146311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P08AtanMagnitude) = N3.frac (263509249462500000000) (302046848791218146311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P08AtanReduced = N3.frac (263509249462500000000) (302046848791218146311) := rfl
  have hInt14 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263509249462500000000 : Int) * 302046848791218146311 = (263509249462500000000 : Int) * 302046848791218146311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P08AtanMagnitude) = q11EdgeS004G017082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P08AtanIndex_exact : atIdx q11EdgeS004G017082P08AtanReduced = q11EdgeS004G017082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P08AtanReduced = N3.frac (263509249462500000000) (302046848791218146311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (302046848791218146311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302046848791218146310 rfl
  have hInt12 : (1 : Int) * 302046848791218146311 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1806027146908781853689 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (302046848791218146311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302046848791218146310 rfl
  have hInt24 : (3 : Int) * 302046848791218146311 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1201933449326345561067 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (302046848791218146311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302046848791218146310 rfl
  have hInt36 : (5 : Int) * 302046848791218146311 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597839751743909268445 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G017082P08AtanIndex]
theorem q11EdgeS004G017082P08AtanRatio_exact : (q11EdgeS004G017082P08AtanReduced - (q11EdgeS004G017082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P08AtanReduced * ((q11EdgeS004G017082P08AtanIndex : Rat) / 4)) = q11EdgeS004G017082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P08AtanReduced = N3.frac (263509249462500000000) (302046848791218146311) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G017082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G017082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1208187395164872585244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263509249462500000000 : Int) * 4 - (3 : Int) * 302046848791218146311) * (1208187395164872585244 : Int) = (147896451476345561067 : Int) * 302046848791218146311 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082P08AtanReduced - ((q11EdgeS004G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (147896451476345561067) (1208187395164872585244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263509249462500000000 : Int) * (3 : Int) * (302046848791218146311 : Int) = (197631937096875000000 : Int) * 302046848791218146311 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082P08AtanReduced * ((q11EdgeS004G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (197631937096875000000) (302046848791218146311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 302046848791218146311 + (197631937096875000000 : Int) * 1) * (302046848791218146311 : Int) = (499678785888093146311 : Int) * 1 * 302046848791218146311 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P08AtanReduced * ((q11EdgeS004G017082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (499678785888093146311) (302046848791218146311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1208187395164872585244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (302046848791218146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1998715143552372585244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (499678785888093146311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (147896451476345561067 : Int) * 302046848791218146311 * (1998715143552372585244 : Int) = (147896451476345561067 : Int) * 1208187395164872585244 * (499678785888093146311 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P08AtanReduced - ((q11EdgeS004G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P08AtanReduced * ((q11EdgeS004G017082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (147896451476345561067) (1998715143552372585244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P08AtanRatio = N3.frac (147896451476345561067) (1998715143552372585244) := rfl
  have hInt35 : (1998715143552372585244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1998715143552372585244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (147896451476345561067 : Int) * 1998715143552372585244 = (147896451476345561067 : Int) * 1998715143552372585244 := rfl
  have hBridge38 : ((q11EdgeS004G017082P08AtanReduced - ((q11EdgeS004G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P08AtanReduced * ((q11EdgeS004G017082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P08AtanDown_exact : rdn q11EdgeS004G017082P08AtanRatio = q11EdgeS004G017082P08AtanDown := by
  have hBridge1 : q11EdgeS004G017082P08AtanRatio = N3.frac (147896451476345561067) (1998715143552372585244) := rfl
  have hInt2 : 0 < (1998715143552372585244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81359201499 : Int) * 1998715143552372585244 ≤ (147896451476345561067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1670714386259031316236 rfl
  have hInt4 : (147896451476345561067 : Int) * 1099511627776 < ((81359201499 : Int)+1) * 1998715143552372585244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328000757293341269007 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P08AtanRatio) = N3.frac (81359201499) 1099511627776 := root129_rdn_cert (81359201499 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81359201499 : Int) * 1099511627776 = (81359201499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P08AtanRatio) = q11EdgeS004G017082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P08AtanUp_exact : rup q11EdgeS004G017082P08AtanRatio = q11EdgeS004G017082P08AtanUp := by
  have hBridge1 : q11EdgeS004G017082P08AtanRatio = N3.frac (147896451476345561067) (1998715143552372585244) := rfl
  have hInt2 : 0 < (1998715143552372585244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81359201500 : Int)-1) * 1998715143552372585244 < (147896451476345561067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1670714386259031316235 rfl
  have hInt4 : (147896451476345561067 : Int) * 1099511627776 ≤ (81359201500 : Int) * 1998715143552372585244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328000757293341269008 rfl
  have hBridge5 : (rup q11EdgeS004G017082P08AtanRatio) = N3.frac (81359201500) 1099511627776 := root129_rup_cert (81359201500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P08AtanUp = N3.frac (20339800375) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81359201500 : Int) * 274877906944 = (20339800375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P08AtanRatio) = q11EdgeS004G017082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P08AtanH0 : Rat := ((992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G017082P08AtanH1 : Rat := ((819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G017082P08AtanH2 : Rat := ((135517401697659504394687260111159772686625680156222637617617683898092332677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G017082P08AtanH3 : Rat := ((16008360883158818274842380410594940349838499173015 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G017082P08AtanH4 : Rat := ((13238610138743926967144927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G017082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P08AtanP1 : Rat := ((6619319668554883847001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G017082P08AtanP2 : Rat := ((43815392874517537348126340314998629176694001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G017082P08AtanP3 : Rat := ((290028091839753444735449742181500780995695005534517076645878541001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G017082P08AtanP4 : Rat := ((1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G017082P08AtanP5 : Rat := ((12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G017082P08AtanP6 : Rat := ((84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G017082P08AtanH6_exact : hsum (-q11EdgeS004G017082P08AtanDown ^ 2) 6 0 = q11EdgeS004G017082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge8 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (-6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P08AtanH5_exact : hsum (-q11EdgeS004G017082P08AtanDown ^ 2) 5 1 = q11EdgeS004G017082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge8 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (-6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6619319668554883847001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH6)) = q11EdgeS004G017082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P08AtanDown ^ 2) 5 0 q11EdgeS004G017082P08AtanH6 q11EdgeS004G017082P08AtanH5 q11EdgeS004G017082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_757c89e00f5c7bed : q11EdgeS004G017082P08AtanH4 = N3.frac (13238610138743926967144927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanH4_exact : hsum (-q11EdgeS004G017082P08AtanDown ^ 2) 4 2 = q11EdgeS004G017082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge8 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (-6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P08AtanH4 = N3.frac (13238610138743926967144927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_757c89e00f5c7bed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6619319668554883847001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6619319668554883847001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH5) = N3.frac (-6619319668554883847001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6619319668554883847001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13238610138743926967144927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH5)) = N3.frac (13238610138743926967144927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13238610138743926967144927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13238610138743926967144927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH5)) = q11EdgeS004G017082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P08AtanDown ^ 2) 4 1 q11EdgeS004G017082P08AtanH5 q11EdgeS004G017082P08AtanH4 q11EdgeS004G017082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d86cc9b9b50a5815 : q11EdgeS004G017082P08AtanH3 = N3.frac (16008360883158818274842380410594940349838499173015) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanH3_exact : hsum (-q11EdgeS004G017082P08AtanDown ^ 2) 3 3 = q11EdgeS004G017082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge8 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (-6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P08AtanH3 = N3.frac (16008360883158818274842380410594940349838499173015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d86cc9b9b50a5815
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P08AtanH4 = N3.frac (13238610138743926967144927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_757c89e00f5c7bed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6619319668554883847001 : Int) * (13238610138743926967144927 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9736732497301975056878964183453266625251257103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH4) = N3.frac (-9736732497301975056878964183453266625251257103) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9736732497301975056878964183453266625251257103 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16008360883158818274842380410594940349838499173015 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH4)) = N3.frac (16008360883158818274842380410594940349838499173015) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16008360883158818274842380410594940349838499173015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16008360883158818274842380410594940349838499173015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH4)) = q11EdgeS004G017082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P08AtanDown ^ 2) 3 2 q11EdgeS004G017082P08AtanH4 q11EdgeS004G017082P08AtanH3 q11EdgeS004G017082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2570574215789ce : q11EdgeS004G017082P08AtanH2 = N3.frac (135517401697659504394687260111159772686625680156222637617617683898092332677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanH2_exact : hsum (-q11EdgeS004G017082P08AtanDown ^ 2) 2 4 = q11EdgeS004G017082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge8 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (-6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P08AtanH2 = N3.frac (135517401697659504394687260111159772686625680156222637617617683898092332677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2570574215789ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P08AtanH3 = N3.frac (16008360883158818274842380410594940349838499173015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d86cc9b9b50a5815
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6619319668554883847001 : Int) * (16008360883158818274842380410594940349838499173015 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-105964458055217796645329489208990606418115980640004431549198720287878015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH3) = N3.frac (-105964458055217796645329489208990606418115980640004431549198720287878015) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-105964458055217796645329489208990606418115980640004431549198720287878015 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135517401697659504394687260111159772686625680156222637617617683898092332677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH3)) = N3.frac (135517401697659504394687260111159772686625680156222637617617683898092332677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135517401697659504394687260111159772686625680156222637617617683898092332677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135517401697659504394687260111159772686625680156222637617617683898092332677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH3)) = q11EdgeS004G017082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P08AtanDown ^ 2) 2 3 q11EdgeS004G017082P08AtanH3 q11EdgeS004G017082P08AtanH2 q11EdgeS004G017082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ca6c1d2657cc767 : q11EdgeS004G017082P08AtanH1 = N3.frac (819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanH1_exact : hsum (-q11EdgeS004G017082P08AtanDown ^ 2) 1 5 = q11EdgeS004G017082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge8 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (-6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P08AtanH1 = N3.frac (819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ca6c1d2657cc767
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P08AtanH2 = N3.frac (135517401697659504394687260111159772686625680156222637617617683898092332677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2570574215789ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6619319668554883847001 : Int) * (135517401697659504394687260111159772686625680156222637617617683898092332677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-897033002488770564196462969659166882391755234772073360395896402161156323423086238436915660751677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH2) = N3.frac (-897033002488770564196462969659166882391755234772073360395896402161156323423086238436915660751677) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-897033002488770564196462969659166882391755234772073360395896402161156323423086238436915660751677 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH2)) = N3.frac (819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH2)) = q11EdgeS004G017082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P08AtanDown ^ 2) 1 4 q11EdgeS004G017082P08AtanH2 q11EdgeS004G017082P08AtanH1 q11EdgeS004G017082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f98c63c8e8a56f93 : q11EdgeS004G017082P08AtanH0 = N3.frac (992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanH0_exact : hsum (-q11EdgeS004G017082P08AtanDown ^ 2) 0 6 = q11EdgeS004G017082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge8 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (-6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P08AtanH0 = N3.frac (992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f98c63c8e8a56f93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P08AtanH1 = N3.frac (819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ca6c1d2657cc767
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6619319668554883847001 : Int) * (819663909822084070029493967966300063474865975402995096348423329805071125455277353043529656488326729 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1808539146629972576341892506830632357275764538064764595890389896042703230529382962309021503522897033761226915878978263243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH1) = N3.frac (-1808539146629972576341892506830632357275764538064764595890389896042703230529382962309021503522897033761226915878978263243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1808539146629972576341892506830632357275764538064764595890389896042703230529382962309021503522897033761226915878978263243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH1)) = N3.frac (992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P08AtanDown ^ 2)) * q11EdgeS004G017082P08AtanH1)) = q11EdgeS004G017082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P08AtanDown ^ 2) 0 5 q11EdgeS004G017082P08AtanH1 q11EdgeS004G017082P08AtanH0 q11EdgeS004G017082P08AtanH1_exact hBridge33
theorem q11EdgeS004G017082P08AtanP0_exact : (q11EdgeS004G017082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec52b3f60991d5e0 : q11EdgeS004G017082P08AtanP1 = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanP1_exact : (q11EdgeS004G017082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P08AtanP1 = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec52b3f60991d5e0
  have hBridge2 : q11EdgeS004G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge10 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6619319668554883847001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P08AtanP0 * (q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6619319668554883847001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6619319668554883847001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P08AtanP0 * (q11EdgeS004G017082P08AtanDown ^ 2)) = q11EdgeS004G017082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08AtanDown ^ 2) 0 q11EdgeS004G017082P08AtanP0 q11EdgeS004G017082P08AtanP1 q11EdgeS004G017082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_722470981474fad2 : q11EdgeS004G017082P08AtanP2 = N3.frac (43815392874517537348126340314998629176694001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanP2_exact : (q11EdgeS004G017082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P08AtanP2 = N3.frac (43815392874517537348126340314998629176694001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_722470981474fad2
  have hBridge2 : q11EdgeS004G017082P08AtanP1 = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec52b3f60991d5e0
  have hBridge3 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge10 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6619319668554883847001 : Int) * (6619319668554883847001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (43815392874517537348126340314998629176694001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P08AtanP1 * (q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (43815392874517537348126340314998629176694001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43815392874517537348126340314998629176694001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (43815392874517537348126340314998629176694001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P08AtanP1 * (q11EdgeS004G017082P08AtanDown ^ 2)) = q11EdgeS004G017082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08AtanDown ^ 2) 1 q11EdgeS004G017082P08AtanP1 q11EdgeS004G017082P08AtanP2 q11EdgeS004G017082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c9d7c47ac371cdc : q11EdgeS004G017082P08AtanP3 = N3.frac (290028091839753444735449742181500780995695005534517076645878541001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanP3_exact : (q11EdgeS004G017082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P08AtanP3 = N3.frac (290028091839753444735449742181500780995695005534517076645878541001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c9d7c47ac371cdc
  have hBridge2 : q11EdgeS004G017082P08AtanP2 = N3.frac (43815392874517537348126340314998629176694001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_722470981474fad2
  have hBridge3 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge10 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43815392874517537348126340314998629176694001 : Int) * (6619319668554883847001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (290028091839753444735449742181500780995695005534517076645878541001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P08AtanP2 * (q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (290028091839753444735449742181500780995695005534517076645878541001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290028091839753444735449742181500780995695005534517076645878541001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (290028091839753444735449742181500780995695005534517076645878541001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P08AtanP2 * (q11EdgeS004G017082P08AtanDown ^ 2)) = q11EdgeS004G017082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08AtanDown ^ 2) 2 q11EdgeS004G017082P08AtanP2 q11EdgeS004G017082P08AtanP3 q11EdgeS004G017082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_76056e37c2d7f1e4 : q11EdgeS004G017082P08AtanP4 = N3.frac (1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanP4_exact : (q11EdgeS004G017082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P08AtanP4 = N3.frac (1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76056e37c2d7f1e4
  have hBridge2 : q11EdgeS004G017082P08AtanP3 = N3.frac (290028091839753444735449742181500780995695005534517076645878541001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c9d7c47ac371cdc
  have hBridge3 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge10 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290028091839753444735449742181500780995695005534517076645878541001 : Int) * (6619319668554883847001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P08AtanP3 * (q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P08AtanP3 * (q11EdgeS004G017082P08AtanDown ^ 2)) = q11EdgeS004G017082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08AtanDown ^ 2) 3 q11EdgeS004G017082P08AtanP3 q11EdgeS004G017082P08AtanP4 q11EdgeS004G017082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fdfc003df285157b : q11EdgeS004G017082P08AtanP5 = N3.frac (12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanP5_exact : (q11EdgeS004G017082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P08AtanP5 = N3.frac (12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fdfc003df285157b
  have hBridge2 : q11EdgeS004G017082P08AtanP4 = N3.frac (1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76056e37c2d7f1e4
  have hBridge3 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge10 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1919788652748322184346515262285685349063729348798574974214602119369057166270027989388001 : Int) * (6619319668554883847001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P08AtanP4 * (q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P08AtanP4 * (q11EdgeS004G017082P08AtanDown ^ 2)) = q11EdgeS004G017082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08AtanDown ^ 2) 4 q11EdgeS004G017082P08AtanP4 q11EdgeS004G017082P08AtanP5 q11EdgeS004G017082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_609ae43f0bf470af : q11EdgeS004G017082P08AtanP6 = N3.frac (84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanP6_exact : (q11EdgeS004G017082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P08AtanP6 = N3.frac (84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_609ae43f0bf470af
  have hBridge2 : q11EdgeS004G017082P08AtanP5 = N3.frac (12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fdfc003df285157b
  have hBridge3 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81359201499 : Int) * (81359201499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6619319668554883847001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P08AtanDown ^ 2) = (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanDown) := pow_two q11EdgeS004G017082P08AtanDown
  have hBridge10 : (q11EdgeS004G017082P08AtanDown ^ 2) = N3.frac (6619319668554883847001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12707694788605451001911466128008201557882630678713545171768530500693006653851612724368691131219227198509235001 : Int) * (6619319668554883847001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P08AtanP5 * (q11EdgeS004G017082P08AtanDown ^ 2)) = N3.frac (84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P08AtanP5 * (q11EdgeS004G017082P08AtanDown ^ 2)) = q11EdgeS004G017082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P08AtanDown ^ 2) 5 q11EdgeS004G017082P08AtanP5 q11EdgeS004G017082P08AtanP6 q11EdgeS004G017082P08AtanP5_exact hBridge19
def q11EdgeS004G017082P08AtanSeries : QI := ⟨((1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989 : Rat) / (5005 * 2 ^ 520)), ((1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G017082P08AtanShifted : QI := ⟨((1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G017082P08AtanPositive : QI := ⟨((1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G017082P08AtanValue : QI := ⟨((234590169451 : Rat) / 274877906944), ((469180338903 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8e877bff0672f14f : q11EdgeS004G017082P08AtanSeries.lo = N3.frac (1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_043a93ac1e8fffd6 : q11EdgeS004G017082P08AtanSeries.hi = N3.frac (1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanSeries_exact : atser q11EdgeS004G017082P08AtanRatio = q11EdgeS004G017082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P08AtanRatio q11EdgeS004G017082P08AtanDown q11EdgeS004G017082P08AtanUp q11EdgeS004G017082P08AtanH0 q11EdgeS004G017082P08AtanP6 q11EdgeS004G017082P08AtanSeries
    q11EdgeS004G017082P08AtanDown_exact q11EdgeS004G017082P08AtanUp_exact q11EdgeS004G017082P08AtanH0_exact q11EdgeS004G017082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P08AtanDown = N3.frac (81359201499) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P08AtanUp = N3.frac (20339800375) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G017082P08AtanH0 = N3.frac (992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f98c63c8e8a56f93
  have hBridge7 : q11EdgeS004G017082P08AtanP6 = N3.frac (84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_609ae43f0bf470af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (81359201499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81359201499 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G017082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (81359201499 : Int) * (992357663916829834441186988714328939259660965701186287843913462372106631245954476970104439509330168069061494293628806686517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (80737427137686280077595342279546127117793688390907743016028769645850977928653699720391882093114049834450309862057384755119255129488983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanH0) = N3.frac (80737427137686280077595342279546127117793688390907743016028769645850977928653699720391882093114049834450309862057384755119255129488983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (81359201499 : Int) * (84116294056208458679778825447739738366922034481306073980536547873293018116827988288519213330602301008822794801160355877580438082001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6843634517468200021676340976356206267903950999787606821675074002557106581636865821888446825697439510809864739011935032854615838494212444119499 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanP6) = N3.frac (6843634517468200021676340976356206267903950999787606821675074002557106581636865821888446825697439510809864739011935032854615838494212444119499) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6843634517468200021676340976356206267903950999787606821675074002557106581636865821888446825697439510809864739011935032854615838494212444119499 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6843634517468200021676340976356206267903950999787606821675074002557106581636865821888446825697439510809864739011935032854615838494212444119499 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanP6) / (13 : Rat)) = N3.frac (6843634517468200021676340976356206267903950999787606821675074002557106581636865821888446825697439510809864739011935032854615838494212444119499) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((80737427137686280077595342279546127117793688390907743016028769645850977928653699720391882093114049834450309862057384755119255129488983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6843634517468200021676340976356206267903950999787606821675074002557106581636865821888446825697439510809864739011935032854615838494212444119499 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanH0) - ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanP6) / (13 : Rat))) = N3.frac (1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((80737427137686280077595342279546127117793688390907743016028769645850977928653699720391882093114049834450309862057384755119255129488983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6843634517468200021676340976356206267903950999787606821675074002557106581636865821888446825697439510809864739011935032854615838494212444119499 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1268872283588051906325573317804423277626123733136350219350835535973059950816809041832665171530277637999049396421390366724864261493359992000209054330047688774219 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanH0) + ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanP6) / (13 : Rat))) = N3.frac (1268872283588051906325573317804423277626123733136350219350835535973059950816809041832665171530277637999049396421390366724864261493359992000209054330047688774219) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20339800375 : Int) * 1099511627776 - (81359201499 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G017082P08AtanUp - q11EdgeS004G017082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1268872283588051906325573317804423277626123733136350219350835535973059950816809041832665171530277637999049396421390366724864261493359992000209054330047688774219 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanH0) + ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P08AtanUp - q11EdgeS004G017082P08AtanDown)) = N3.frac (1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G017082P08AtanSeries.lo = N3.frac (1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e877bff0672f14f
  have hBridge52 : q11EdgeS004G017082P08AtanSeries.hi = N3.frac (1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_043a93ac1e8fffd6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanH0) - ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanP6) / (13 : Rat))) = q11EdgeS004G017082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanH0) + ((q11EdgeS004G017082P08AtanDown * q11EdgeS004G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P08AtanUp - q11EdgeS004G017082P08AtanDown)) = q11EdgeS004G017082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4ddccb7df80bf48 : q11EdgeS004G017082P08AtanShifted.lo = N3.frac (1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d33317a38226581b : q11EdgeS004G017082P08AtanShifted.hi = N3.frac (1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanShifted_exact : atanS q11EdgeS004G017082P08AtanReduced = q11EdgeS004G017082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P08AtanReduced q11EdgeS004G017082P08AtanRatio q11EdgeS004G017082P08AtanIndex q11EdgeS004G017082P08AtanSeries q11EdgeS004G017082P08AtanShifted
    q11EdgeS004G017082P08AtanIndex_exact q11EdgeS004G017082P08AtanRatio_exact q11EdgeS004G017082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P08AtanSeries.lo = N3.frac (1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e877bff0672f14f
  have hBridge9 : q11EdgeS004G017082P08AtanSeries.hi = N3.frac (1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_043a93ac1e8fffd6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1268872283588046636726994867290406586843571938857523933308565699515807261009827072860597311143594783894993609392967043129015222303384693946013413786465716759989 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G017082P08AtanSeries.lo) = N3.frac (1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1268872283603676257819904858922488171761238530496621953054873716583110031399734027385458098458979770044882173737045300515126901640951709118483892198005671105099 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G017082P08AtanSeries.hi) = N3.frac (1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P08AtanShifted.lo = N3.frac (1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4ddccb7df80bf48
  have hBridge21 : q11EdgeS004G017082P08AtanShifted.hi = N3.frac (1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d33317a38226581b
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G017082P08AtanSeries.lo) = q11EdgeS004G017082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G017082P08AtanSeries.hi) = q11EdgeS004G017082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_23726de67c6915c6 : q11EdgeS004G017082P08AtanPositive.lo = N3.frac (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_516bd00febb5c012 : q11EdgeS004G017082P08AtanPositive.hi = N3.frac (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P08AtanPositive_exact : atanP q11EdgeS004G017082P08AtanMagnitude = q11EdgeS004G017082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P08AtanMagnitude q11EdgeS004G017082P08AtanReduced q11EdgeS004G017082P08AtanShifted q11EdgeS004G017082P08AtanPositive
    q11EdgeS004G017082P08AtanReduced_exact q11EdgeS004G017082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P08AtanMagnitude = N3.frac (302046848791218146311) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (1 : Int) * 263509249462500000000 < (302046848791218146311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38537599328718146310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P08AtanShifted.lo = N3.frac (1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4ddccb7df80bf48
  have hBridge24 : q11EdgeS004G017082P08AtanShifted.hi = N3.frac (1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d33317a38226581b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1175277548857449930514433153547450031647410323976972279543824342855563664211794795956189663503847973960059265560138887594373417985917742028839713815458076764755836155044213339 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P08AtanShifted.hi) = N3.frac (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1175277548855959373691647857319369431316160247836683048598950077289127717539649276763353606877352839566336228808884467560924019625014555610334200034243434693389433862239636901 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P08AtanShifted.lo) = N3.frac (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P08AtanPositive.lo = N3.frac (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23726de67c6915c6
  have hBridge46 : q11EdgeS004G017082P08AtanPositive.hi = N3.frac (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_516bd00febb5c012
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P08AtanShifted.hi) = q11EdgeS004G017082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P08AtanShifted.lo) = q11EdgeS004G017082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P08AtanValue_exact : atanI q11EdgeS004G017082P08AtanArgument = q11EdgeS004G017082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P08AtanArgument q11EdgeS004G017082P08AtanMagnitude q11EdgeS004G017082P08AtanPositive q11EdgeS004G017082P08AtanValue
    q11EdgeS004G017082P08AtanMagnitude_exact q11EdgeS004G017082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P08AtanArgument = N3.frac (302046848791218146311) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (0 : Int) * 263509249462500000000 ≤ (302046848791218146311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302046848791218146311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P08AtanPositive.lo = N3.frac (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23726de67c6915c6
  have hBridge10 : q11EdgeS004G017082P08AtanPositive.hi = N3.frac (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_516bd00febb5c012
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (938360677804 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 402256483520456707376569141408181437021475416085528617424402333372057140956711312268877969020659061203828342835910752581778470475208206616350092608469854415890961025441202176 rfl
  have hInt13 : (1398208337638160839482563360659816463566971099793241782443707026774727130697616498778099886240583953982904826217400345117874272620719157460838483071054694806742488259638676901 : Int) * 1099511627776 < ((938360677804 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1236075515731562298565032301854031938662953927959025309711984996360057824143828302450198712188455969450190442569933062958334766426007432606840835450012833584109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P08AtanPositive.lo) = N3.frac (938360677804) 1099511627776 := root129_rdn_cert (938360677804 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((938360677806 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 402809051788546940005700686872722171657733405140002577732946499437904838284892793356696471176562499411417234336980960054502882166828542850770586860667559286401430671016853503 rfl
  have hInt17 : (1398208337639651396313540316884157158927929183149842080267003439061385847005443954619596517692581786450223246374700340304593764908651562957044563036775415074224845192735666779 : Int) * 1099511627776 ≤ (938360677806 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1235522947463472065935900756389491204026695938904551349403440830294210126815646821362380210032552531242601551068862855485610354734387096372420341197815128713598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G017082P08AtanPositive.hi) = N3.frac (938360677806) 1099511627776 := root129_rup_cert (938360677806 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P08AtanValue.lo = N3.frac (234590169451) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G017082P08AtanValue.hi = N3.frac (469180338903) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (938360677804 : Int) * 274877906944 = (234590169451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P08AtanPositive.lo) = q11EdgeS004G017082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (938360677806 : Int) * 549755813888 = (469180338903 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P08AtanPositive.hi) = q11EdgeS004G017082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P08 : EV := ⟨⟨((-125081873455 : Rat) / 1099511627776), ((-62540936725 : Rat) / 549755813888)⟩, ⟨((66958735619 : Rat) / 549755813888), ((267834942483 : Rat) / 2199023255552)⟩, ⟨((234590169451 : Rat) / 274877906944), ((469180338903 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G017082P08AtU_exact : edge q11EdgeS004G017082P08U q11EdgeS004G017082Y = q11EdgeS004G017082P08 := by
  refine q11Edge082_exact q11EdgeS004G017082P08U q11EdgeS004G017082Y q11EdgeS004G017082P08LogArgument q11EdgeS004G017082P08AtanArgument q11EdgeS004G017082P08LogValue q11EdgeS004G017082P08AtanValue q11EdgeS004G017082P08
    q11EdgeS004G017082P08LogArgument_exact q11EdgeS004G017082P08AtanArgument_exact q11EdgeS004G017082P08LogValue_exact q11EdgeS004G017082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P08U = N3.frac (302046848791218146311) (354871197835153445000) := rfl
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
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (302046848791218146311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302046848791218146311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P08LogValue.lo = N3.frac (66958735619) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G017082P08LogValue.hi = N3.frac (267834942483) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (66958735619 : Int) * (549755813888 : Int) = (66958735619 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.lo) = N3.frac (66958735619) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (267834942483 : Int) * (2199023255552 : Int) = (267834942483 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.hi) = N3.frac (267834942483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P08AtanValue.lo = N3.frac (234590169451) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G017082P08AtanValue.hi = N3.frac (469180338903) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((66958735619 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-482797078269 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.lo) - (1 : Rat)) = N3.frac (-482797078269) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (302046848791218146311 : Int) * (-482797078269 : Int) * (195092504191274245813342044160000 : Int) = (-145827336096758555424364960615659 : Int) * 354871197835153445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.lo) - (1 : Rat))) = N3.frac (-145827336096758555424364960615659) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (609664075597732018166693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (234590169451 : Int) * (609664075597732018166693888 : Int) = (386354246770710660438046875 : Int) * 70974239567030689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P08AtanValue.lo) = N3.frac (386354246770710660438046875) (609664075597732018166693888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (609664075597732018166693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-145827336096758555424364960615659 : Int) * 609664075597732018166693888 + (386354246770710660438046875 : Int) * 195092504191274245813342044160000) * (195092504191274245813342044160000 : Int) = (-22193977130131144084189960615659 : Int) * 195092504191274245813342044160000 * 609664075597732018166693888 := rfl
  have hBridge57 : ((q11EdgeS004G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P08AtanValue.lo)) = N3.frac (-22193977130131144084189960615659) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((267834942483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1931188313069 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1931188313069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (302046848791218146311 : Int) * (-1931188313069 : Int) * (780370016765096983253368176640000 : Int) = (-583309344384919893755921315438459 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.hi) - (1 : Rat))) = N3.frac (-583309344384919893755921315438459) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (469180338903 : Int) * (1219328151195464036333387776 : Int) = (772708493543068253685234375 : Int) * 70974239567030689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P08AtanValue.hi) = N3.frac (772708493543068253685234375) (1219328151195464036333387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-583309344384919893755921315438459 : Int) * 1219328151195464036333387776 + (772708493543068253685234375 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (-88775908517356211397371315438459 : Int) * 780370016765096983253368176640000 * 1219328151195464036333387776 := rfl
  have hBridge77 : ((q11EdgeS004G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P08AtanValue.hi)) = N3.frac (-88775908517356211397371315438459) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (195092504191274245813342044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-125081873455 : Int) * 195092504191274245813342044160000 ≤ (-22193977130131144084189960615659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98211121664116735331583567855616 rfl
  have hInt80 : (-22193977130131144084189960615659 : Int) * 1099511627776 < ((-125081873455 : Int)+1) * 195092504191274245813342044160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96881382527157510481758476304383 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P08AtanValue.lo))) = N3.frac (-125081873455) 1099511627776 := root129_rdn_cert (-125081873455 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-125081873450 : Int)-1) * 780370016765096983253368176640000 < (-88775908517356211397371315438459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755018511491565934764680141602815 rfl
  have hInt84 : (-88775908517356211397371315438459 : Int) * 1099511627776 ≤ (-125081873450 : Int) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25351505273531048488688035037184 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P08AtanValue.hi))) = N3.frac (-125081873450) 1099511627776 := root129_rup_cert (-125081873450 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P08.g.lo = N3.frac (-125081873455) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-125081873455 : Int) * 1099511627776 = (-125081873455 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P08AtanValue.lo))) = q11EdgeS004G017082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P08.g.hi = N3.frac (-62540936725) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-125081873450 : Int) * 549755813888 = (-62540936725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P08AtanValue.hi))) = q11EdgeS004G017082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P08.l.lo = N3.frac (66958735619) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (66958735619 : Int) * 549755813888 = (66958735619 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.lo) = q11EdgeS004G017082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P08.l.hi = N3.frac (267834942483) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (267834942483 : Int) * 2199023255552 = (267834942483 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P08LogValue.hi) = q11EdgeS004G017082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P08.a.lo = N3.frac (234590169451) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (234590169451 : Int) * 274877906944 = (234590169451 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G017082P08AtanValue.lo = q11EdgeS004G017082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P08.a.hi = N3.frac (469180338903) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (469180338903 : Int) * 549755813888 = (469180338903 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G017082P08AtanValue.hi = q11EdgeS004G017082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P08_exact : edge (q11EdgeS004G017082X - pinnedEdge 8) q11EdgeS004G017082Y = q11EdgeS004G017082P08 := by
  rw [q11EdgeS004G017082P08U_exact]
  exact q11EdgeS004G017082P08AtU_exact

end Li2Lean.P0.Q11Data
end
