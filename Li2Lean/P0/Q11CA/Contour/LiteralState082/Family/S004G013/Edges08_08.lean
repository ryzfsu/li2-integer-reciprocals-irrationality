/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082P08U : Rat := ((4969848606288152260799 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082P08LogArgument : Rat := ((39907947961040846840980848917791574912118401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082P08AtanArgument : Rat := ((4969848606288152260799 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082P08U_exact : q11EdgeS004G013082X - pinnedEdge 8 = q11EdgeS004G013082P08U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (40 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (4969848606288152260799 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 8) = N3.frac (4969848606288152260799) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P08U = N3.frac (4969848606288152260799) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4969848606288152260799 : Int) * 5580025277611661005000 = (4969848606288152260799 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 8) = q11EdgeS004G013082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P08LogArgument_exact : q11EdgeS004G013082P08U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P08LogArgument := by
  have hBridge1 : q11EdgeS004G013082P08U = N3.frac (4969848606288152260799) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4969848606288152260799 : Int) * (4969848606288152260799 : Int) * (31136682098785094467084575955037610025000000 : Int) = (24699395169424289459378348917791574912118401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082P08U * q11EdgeS004G013082P08U) = N3.frac (24699395169424289459378348917791574912118401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08U ^ 2) = (q11EdgeS004G013082P08U * q11EdgeS004G013082P08U) := pow_two q11EdgeS004G013082P08U
  have hBridge8 : (q11EdgeS004G013082P08U ^ 2) = N3.frac (24699395169424289459378348917791574912118401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24699395169424289459378348917791574912118401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (39907947961040846840980848917791574912118401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P08U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P08LogArgument = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39907947961040846840980848917791574912118401 : Int) * 31136682098785094467084575955037610025000000 = (39907947961040846840980848917791574912118401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082P08U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P08AtanArgument_exact : q11EdgeS004G013082P08U / q11EdgeS004G013082Y = q11EdgeS004G013082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P08U = N3.frac (4969848606288152260799) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4969848606288152260799 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (4969848606288152260799 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P08U / q11EdgeS004G013082Y) = N3.frac (4969848606288152260799) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P08AtanArgument = N3.frac (4969848606288152260799) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4969848606288152260799 : Int) * 3899814456050000000000 = (4969848606288152260799 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P08U / q11EdgeS004G013082Y) = q11EdgeS004G013082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P08LogK : Int := 0
def q11EdgeS004G013082P08LogDown : Rat := ((1409246260877 : Rat) / 1099511627776)
def q11EdgeS004G013082P08LogUp : Rat := ((704623130439 : Rat) / 549755813888)
def q11EdgeS004G013082P08LogY : Rat := ((309734633101 : Rat) / 2508757888653)
theorem q11EdgeS004G013082P08LogK_exact : logRed q11EdgeS004G013082P08LogArgument = q11EdgeS004G013082P08LogK := by
  have hBridge1 : q11EdgeS004G013082P08LogArgument = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3885224218819914578458083082000123877441601 : Int) * 39907947961040846840980848917791574912118401 + (-4979699681864645162663816565577174489771883 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P08LogArgument.num = (39907947961040846840980848917791574912118401 : Int) ∧ q11EdgeS004G013082P08LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (3885224218819914578458083082000123877441601) (-4979699681864645162663816565577174489771883) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 39907947961040846840980848917791574912118401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (39907947961040846840980848917791574912118401 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 39907947961040846840980848917791574912118401 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39907947961040846840980848917791574912118401 : Int) * 1 * (31136682098785094467084575955037610025000000 : Int) = (39907947961040846840980848917791574912118401 : Int) * 31136682098785094467084575955037610025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P08LogArgument / pow2z (0 : Int)) = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (39907947961040846840980848917791574912118401 : Int) * 3 ≤ (4 : Int) * 31136682098785094467084575955037610025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4822884512017837345395757066775715363644797 rfl
  have hBridge42 : (q11EdgeS004G013082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt45 : (2 : Int) * 31136682098785094467084575955037610025000000 ≤ (39907947961040846840980848917791574912118401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57450479685552351588773394843299504686355203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39907947961040846840980848917791574912118401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G013082P08LogDown_exact : rdn (q11EdgeS004G013082P08LogArgument / pow2z q11EdgeS004G013082P08LogK) = q11EdgeS004G013082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogArgument = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39907947961040846840980848917791574912118401 : Int) * 1 * (31136682098785094467084575955037610025000000 : Int) = (39907947961040846840980848917791574912118401 : Int) * 31136682098785094467084575955037610025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P08LogArgument / pow2z q11EdgeS004G013082P08LogK) = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31136682098785094467084575955037610025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1409246260877 : Int) * 31136682098785094467084575955037610025000000 ≤ (39907947961040846840980848917791574912118401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15206619232201002087489339084206740027306176 rfl
  have hInt18 : (39907947961040846840980848917791574912118401 : Int) * 1099511627776 < ((1409246260877 : Int)+1) * 31136682098785094467084575955037610025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15930062866584092379595236870830869997693823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P08LogArgument / pow2z q11EdgeS004G013082P08LogK)) = N3.frac (1409246260877) 1099511627776 := root129_rdn_cert (1409246260877 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P08LogDown = N3.frac (1409246260877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1409246260877 : Int) * 1099511627776 = (1409246260877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P08LogArgument / pow2z q11EdgeS004G013082P08LogK)) = q11EdgeS004G013082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P08LogUp_exact : rup (q11EdgeS004G013082P08LogArgument / pow2z q11EdgeS004G013082P08LogK) = q11EdgeS004G013082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogArgument = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39907947961040846840980848917791574912118401 : Int) * 1 * (31136682098785094467084575955037610025000000 : Int) = (39907947961040846840980848917791574912118401 : Int) * 31136682098785094467084575955037610025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P08LogArgument / pow2z q11EdgeS004G013082P08LogK) = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31136682098785094467084575955037610025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1409246260878 : Int)-1) * 31136682098785094467084575955037610025000000 < (39907947961040846840980848917791574912118401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15206619232201002087489339084206740027306175 rfl
  have hInt18 : (39907947961040846840980848917791574912118401 : Int) * 1099511627776 ≤ (1409246260878 : Int) * 31136682098785094467084575955037610025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15930062866584092379595236870830869997693824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P08LogArgument / pow2z q11EdgeS004G013082P08LogK)) = N3.frac (1409246260878) 1099511627776 := root129_rup_cert (1409246260878 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P08LogUp = N3.frac (704623130439) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1409246260878 : Int) * 549755813888 = (704623130439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P08LogArgument / pow2z q11EdgeS004G013082P08LogK)) = q11EdgeS004G013082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P08LogY_exact : logCoordinate q11EdgeS004G013082P08LogDown = q11EdgeS004G013082P08LogY := by
  have hBridge1 : q11EdgeS004G013082P08LogDown = N3.frac (1409246260877) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1409246260877 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (309734633101 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P08LogDown - (1 : Rat)) = N3.frac (309734633101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1409246260877 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2508757888653 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P08LogDown + (1 : Rat)) = N3.frac (2508757888653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309734633101 : Int) * 1099511627776 * (2508757888653 : Int) = (309734633101 : Int) * 1099511627776 * (2508757888653 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P08LogDown - (1 : Rat)) / (q11EdgeS004G013082P08LogDown + (1 : Rat))) = N3.frac (309734633101) (2508757888653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P08LogDown = ((q11EdgeS004G013082P08LogDown - (1 : Rat)) / (q11EdgeS004G013082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P08LogDown = N3.frac (309734633101) (2508757888653) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt23 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309734633101 : Int) * 2508757888653 = (309734633101 : Int) * 2508757888653 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P08LogDown = q11EdgeS004G013082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P08LogH0 : Rat := ((3821814121762412274454040736867914413173749517045213092897364200882015173351423769636921858284727787012242248715507453276879468 : Rat) / 3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865)
def q11EdgeS004G013082P08LogH1 : Rat := ((203238831513256974885575691952461706018141238636264605984797417529664828045606475038703063102433697003 : Rat) / 604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985)
def q11EdgeS004G013082P08LogH2 : Rat := ((19408959910706705409179180630392294579826715300267871168515871856192529197408 : Rat) / 95987180757952642952986823901147459571231726636728996333184597752796462372665)
def q11EdgeS004G013082P08LogH3 : Rat := ((440970578013183028747328709524649421786711493729575 : Rat) / 3050181829853774961115790912185814692642153000724637)
def q11EdgeS004G013082P08LogH4 : Rat := ((7788438607682793507953812 : Rat) / 69232527582665241807698499)
def q11EdgeS004G013082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P08LogP1 : Rat := ((95935542942211084876201 : Rat) / 6293866143878658346154409)
def q11EdgeS004G013082P08LogP2 : Rat := ((9203628399616827099774420135471644791496192401 : Rat) / 39612751037062012482023258599815775229118870139281)
def q11EdgeS004G013082P08LogP3 : Rat := ((882955087555593599337531327123881741667276196305188403972527961948601 : Rat) / 249317352618058812864900841301681713172030458796698691774505448708562239929)
def q11EdgeS004G013082P08LogP4 : Rat := ((84706775718233398026893794976184636977249630017641225125936854549682275073777073280810144801 : Rat) / 1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961)
def q11EdgeS004G013082P08LogP5 : Rat := ((8126390519412823368053516908492035542432735967450692835624551319083194324373359658504074732760525458866303968781001 : Rat) / 9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049)
def q11EdgeS004G013082P08LogP6 : Rat := ((779609686640305958988110478236618216721017706119982762753769939924168019234155970082008093467142344613371366709279251320305514564965857201 : Rat) / 62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041)
theorem q11EdgeS004G013082P08LogH6_exact : hsum (q11EdgeS004G013082P08LogY ^ 2) 6 0 = q11EdgeS004G013082P08LogH6 := by
  have hBridge1 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt2 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge6 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge8 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P08LogH5_exact : hsum (q11EdgeS004G013082P08LogY ^ 2) 5 1 = q11EdgeS004G013082P08LogH5 := by
  have hBridge1 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt2 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge6 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge8 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95935542942211084876201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6293866143878658346154409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH6)) = q11EdgeS004G013082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 5 0 q11EdgeS004G013082P08LogH6 q11EdgeS004G013082P08LogH5 q11EdgeS004G013082P08LogH6_exact hBridge32
theorem q11EdgeS004G013082P08LogH4_exact : hsum (q11EdgeS004G013082P08LogY ^ 2) 4 2 = q11EdgeS004G013082P08LogH4 := by
  have hBridge1 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt2 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge6 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge8 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogH4 = N3.frac (7788438607682793507953812) (69232527582665241807698499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69232527582665241807698499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95935542942211084876201 : Int) * (1 : Int) * (69232527582665241807698499 : Int) = (95935542942211084876201 : Int) * 6293866143878658346154409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH5) = N3.frac (95935542942211084876201) (69232527582665241807698499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69232527582665241807698499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69232527582665241807698499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69232527582665241807698499 + (95935542942211084876201 : Int) * 9) * (69232527582665241807698499 : Int) = (7788438607682793507953812 : Int) * 9 * 69232527582665241807698499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH5)) = N3.frac (7788438607682793507953812) (69232527582665241807698499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69232527582665241807698499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69232527582665241807698499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7788438607682793507953812 : Int) * 69232527582665241807698499 = (7788438607682793507953812 : Int) * 69232527582665241807698499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH5)) = q11EdgeS004G013082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 4 1 q11EdgeS004G013082P08LogH5 q11EdgeS004G013082P08LogH4 q11EdgeS004G013082P08LogH5_exact hBridge32
theorem q11EdgeS004G013082P08LogH3_exact : hsum (q11EdgeS004G013082P08LogY ^ 2) 3 3 = q11EdgeS004G013082P08LogH3 := by
  have hBridge1 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt2 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge6 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge8 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogH3 = N3.frac (440970578013183028747328709524649421786711493729575) (3050181829853774961115790912185814692642153000724637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P08LogH4 = N3.frac (7788438607682793507953812) (69232527582665241807698499) := rfl
  have hInt19 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69232527582665241807698499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (435740261407682137302255844597973527520307571532091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95935542942211084876201 : Int) * (7788438607682793507953812 : Int) * (435740261407682137302255844597973527520307571532091 : Int) = (747188086500127349296123560953699180914846028212 : Int) * 6293866143878658346154409 * 69232527582665241807698499 := rfl
  have hBridge23 : ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH4) = N3.frac (747188086500127349296123560953699180914846028212) (435740261407682137302255844597973527520307571532091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (435740261407682137302255844597973527520307571532091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3050181829853774961115790912185814692642153000724637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 435740261407682137302255844597973527520307571532091 + (747188086500127349296123560953699180914846028212 : Int) * 7) * (3050181829853774961115790912185814692642153000724637 : Int) = (440970578013183028747328709524649421786711493729575 : Int) * 7 * 435740261407682137302255844597973527520307571532091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH4)) = N3.frac (440970578013183028747328709524649421786711493729575) (3050181829853774961115790912185814692642153000724637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3050181829853774961115790912185814692642153000724637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3050181829853774961115790912185814692642153000724637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (440970578013183028747328709524649421786711493729575 : Int) * 3050181829853774961115790912185814692642153000724637 = (440970578013183028747328709524649421786711493729575 : Int) * 3050181829853774961115790912185814692642153000724637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH4)) = q11EdgeS004G013082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 3 2 q11EdgeS004G013082P08LogH4 q11EdgeS004G013082P08LogH3 q11EdgeS004G013082P08LogH4_exact hBridge32
theorem q11EdgeS004G013082P08LogH2_exact : hsum (q11EdgeS004G013082P08LogY ^ 2) 2 4 = q11EdgeS004G013082P08LogH2 := by
  have hBridge1 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt2 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge6 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge8 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogH2 = N3.frac (19408959910706705409179180630392294579826715300267871168515871856192529197408) (95987180757952642952986823901147459571231726636728996333184597752796462372665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P08LogH3 = N3.frac (440970578013183028747328709524649421786711493729575) (3050181829853774961115790912185814692642153000724637) := rfl
  have hInt19 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3050181829853774961115790912185814692642153000724637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19197436151590528590597364780229491914246345327345799266636919550559292474533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95935542942211084876201 : Int) * (440970578013183028747328709524649421786711493729575 : Int) * (19197436151590528590597364780229491914246345327345799266636919550559292474533 : Int) = (42304751823235363716363170032560533116073994584414380375790461126647344575 : Int) * 6293866143878658346154409 * 3050181829853774961115790912185814692642153000724637 := rfl
  have hBridge23 : ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH3) = N3.frac (42304751823235363716363170032560533116073994584414380375790461126647344575) (19197436151590528590597364780229491914246345327345799266636919550559292474533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19197436151590528590597364780229491914246345327345799266636919550559292474533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95987180757952642952986823901147459571231726636728996333184597752796462372665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19197436151590528590597364780229491914246345327345799266636919550559292474533 + (42304751823235363716363170032560533116073994584414380375790461126647344575 : Int) * 5) * (95987180757952642952986823901147459571231726636728996333184597752796462372665 : Int) = (19408959910706705409179180630392294579826715300267871168515871856192529197408 : Int) * 5 * 19197436151590528590597364780229491914246345327345799266636919550559292474533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH3)) = N3.frac (19408959910706705409179180630392294579826715300267871168515871856192529197408) (95987180757952642952986823901147459571231726636728996333184597752796462372665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95987180757952642952986823901147459571231726636728996333184597752796462372665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95987180757952642952986823901147459571231726636728996333184597752796462372665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19408959910706705409179180630392294579826715300267871168515871856192529197408 : Int) * 95987180757952642952986823901147459571231726636728996333184597752796462372665 = (19408959910706705409179180630392294579826715300267871168515871856192529197408 : Int) * 95987180757952642952986823901147459571231726636728996333184597752796462372665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH3)) = q11EdgeS004G013082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 2 3 q11EdgeS004G013082P08LogH3 q11EdgeS004G013082P08LogH2 q11EdgeS004G013082P08LogH3_exact hBridge32
theorem q11EdgeS004G013082P08LogH1_exact : hsum (q11EdgeS004G013082P08LogY ^ 2) 1 5 = q11EdgeS004G013082P08LogH1 := by
  have hBridge1 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt2 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge6 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge8 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogH1 = N3.frac (203238831513256974885575691952461706018141238636264605984797417529664828045606475038703063102433697003) (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P08LogH2 = N3.frac (19408959910706705409179180630392294579826715300267871168515871856192529197408) (95987180757952642952986823901147459571231726636728996333184597752796462372665) := rfl
  have hInt19 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95987180757952642952986823901147459571231726636728996333184597752796462372665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95935542942211084876201 : Int) * (19408959910706705409179180630392294579826715300267871168515871856192529197408 : Int) * (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 : Int) = (1862009106977256560249594661265091771361272667247103824101267658996071623457191959195191945570087008 : Int) * 6293866143878658346154409 * 95987180757952642952986823901147459571231726636728996333184597752796462372665 := rfl
  have hBridge23 : ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH2) = N3.frac (1862009106977256560249594661265091771361272667247103824101267658996071623457191959195191945570087008) (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 + (1862009106977256560249594661265091771361272667247103824101267658996071623457191959195191945570087008 : Int) * 3) * (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 : Int) = (203238831513256974885575691952461706018141238636264605984797417529664828045606475038703063102433697003 : Int) * 3 * 604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH2)) = N3.frac (203238831513256974885575691952461706018141238636264605984797417529664828045606475038703063102433697003) (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203238831513256974885575691952461706018141238636264605984797417529664828045606475038703063102433697003 : Int) * 604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 = (203238831513256974885575691952461706018141238636264605984797417529664828045606475038703063102433697003 : Int) * 604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH2)) = q11EdgeS004G013082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 1 4 q11EdgeS004G013082P08LogH2 q11EdgeS004G013082P08LogH1 q11EdgeS004G013082P08LogH2_exact hBridge32
theorem q11EdgeS004G013082P08LogH0_exact : hsum (q11EdgeS004G013082P08LogY ^ 2) 0 6 = q11EdgeS004G013082P08LogH0 := by
  have hBridge1 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt2 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge6 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge8 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P08LogH0 = N3.frac (3821814121762412274454040736867914413173749517045213092897364200882015173351423769636921858284727787012242248715507453276879468) (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P08LogH1 = N3.frac (203238831513256974885575691952461706018141238636264605984797417529664828045606475038703063102433697003) (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985) := rfl
  have hInt19 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95935542942211084876201 : Int) * (203238831513256974885575691952461706018141238636264605984797417529664828045606475038703063102433697003 : Int) * (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 : Int) = (19497827648164868000005374077730775331390368921402465225946911561011242676403639727981779617815972316297699910739688999725603 : Int) * 6293866143878658346154409 * 604130467218839154975978291873589842740339897907052506482088449612006269266447849238523613470590829985 := rfl
  have hBridge23 : ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH1) = N3.frac (19497827648164868000005374077730775331390368921402465225946911561011242676403639727981779617815972316297699910739688999725603) (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 + (19497827648164868000005374077730775331390368921402465225946911561011242676403639727981779617815972316297699910739688999725603 : Int) * 1) * (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 : Int) = (3821814121762412274454040736867914413173749517045213092897364200882015173351423769636921858284727787012242248715507453276879468 : Int) * 1 * 3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH1)) = N3.frac (3821814121762412274454040736867914413173749517045213092897364200882015173351423769636921858284727787012242248715507453276879468) (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3821814121762412274454040736867914413173749517045213092897364200882015173351423769636921858284727787012242248715507453276879468 : Int) * 3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 = (3821814121762412274454040736867914413173749517045213092897364200882015173351423769636921858284727787012242248715507453276879468 : Int) * 3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P08LogY ^ 2) * q11EdgeS004G013082P08LogH1)) = q11EdgeS004G013082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 0 5 q11EdgeS004G013082P08LogH1 q11EdgeS004G013082P08LogH0 q11EdgeS004G013082P08LogH1_exact hBridge32
theorem q11EdgeS004G013082P08LogP0_exact : (q11EdgeS004G013082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P08LogP0 := by
  have hBridge1 : q11EdgeS004G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P08LogP1_exact : (q11EdgeS004G013082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P08LogP1 := by
  have hBridge1 : q11EdgeS004G013082P08LogP1 = N3.frac (95935542942211084876201) (6293866143878658346154409) := rfl
  have hBridge2 : q11EdgeS004G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt4 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge8 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge10 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95935542942211084876201 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 1 * 6293866143878658346154409 := rfl
  have hBridge15 : (q11EdgeS004G013082P08LogP0 * (q11EdgeS004G013082P08LogY ^ 2)) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95935542942211084876201 : Int) * 6293866143878658346154409 = (95935542942211084876201 : Int) * 6293866143878658346154409 := rfl
  have hBridge19 : (q11EdgeS004G013082P08LogP0 * (q11EdgeS004G013082P08LogY ^ 2)) = q11EdgeS004G013082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 0 q11EdgeS004G013082P08LogP0 q11EdgeS004G013082P08LogP1 q11EdgeS004G013082P08LogP0_exact hBridge19
theorem q11EdgeS004G013082P08LogP2_exact : (q11EdgeS004G013082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P08LogP2 := by
  have hBridge1 : q11EdgeS004G013082P08LogP2 = N3.frac (9203628399616827099774420135471644791496192401) (39612751037062012482023258599815775229118870139281) := rfl
  have hBridge2 : q11EdgeS004G013082P08LogP1 = N3.frac (95935542942211084876201) (6293866143878658346154409) := rfl
  have hBridge3 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt4 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge8 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge10 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge9.trans hBridge8
  have hInt11 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39612751037062012482023258599815775229118870139281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95935542942211084876201 : Int) * (95935542942211084876201 : Int) * (39612751037062012482023258599815775229118870139281 : Int) = (9203628399616827099774420135471644791496192401 : Int) * 6293866143878658346154409 * 6293866143878658346154409 := rfl
  have hBridge15 : (q11EdgeS004G013082P08LogP1 * (q11EdgeS004G013082P08LogY ^ 2)) = N3.frac (9203628399616827099774420135471644791496192401) (39612751037062012482023258599815775229118870139281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39612751037062012482023258599815775229118870139281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39612751037062012482023258599815775229118870139281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9203628399616827099774420135471644791496192401 : Int) * 39612751037062012482023258599815775229118870139281 = (9203628399616827099774420135471644791496192401 : Int) * 39612751037062012482023258599815775229118870139281 := rfl
  have hBridge19 : (q11EdgeS004G013082P08LogP1 * (q11EdgeS004G013082P08LogY ^ 2)) = q11EdgeS004G013082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 1 q11EdgeS004G013082P08LogP1 q11EdgeS004G013082P08LogP2 q11EdgeS004G013082P08LogP1_exact hBridge19
theorem q11EdgeS004G013082P08LogP3_exact : (q11EdgeS004G013082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P08LogP3 := by
  have hBridge1 : q11EdgeS004G013082P08LogP3 = N3.frac (882955087555593599337531327123881741667276196305188403972527961948601) (249317352618058812864900841301681713172030458796698691774505448708562239929) := rfl
  have hBridge2 : q11EdgeS004G013082P08LogP2 = N3.frac (9203628399616827099774420135471644791496192401) (39612751037062012482023258599815775229118870139281) := rfl
  have hBridge3 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt4 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge8 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge10 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge9.trans hBridge8
  have hInt11 : (39612751037062012482023258599815775229118870139281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (249317352618058812864900841301681713172030458796698691774505448708562239929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9203628399616827099774420135471644791496192401 : Int) * (95935542942211084876201 : Int) * (249317352618058812864900841301681713172030458796698691774505448708562239929 : Int) = (882955087555593599337531327123881741667276196305188403972527961948601 : Int) * 39612751037062012482023258599815775229118870139281 * 6293866143878658346154409 := rfl
  have hBridge15 : (q11EdgeS004G013082P08LogP2 * (q11EdgeS004G013082P08LogY ^ 2)) = N3.frac (882955087555593599337531327123881741667276196305188403972527961948601) (249317352618058812864900841301681713172030458796698691774505448708562239929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249317352618058812864900841301681713172030458796698691774505448708562239929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249317352618058812864900841301681713172030458796698691774505448708562239929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (882955087555593599337531327123881741667276196305188403972527961948601 : Int) * 249317352618058812864900841301681713172030458796698691774505448708562239929 = (882955087555593599337531327123881741667276196305188403972527961948601 : Int) * 249317352618058812864900841301681713172030458796698691774505448708562239929 := rfl
  have hBridge19 : (q11EdgeS004G013082P08LogP2 * (q11EdgeS004G013082P08LogY ^ 2)) = q11EdgeS004G013082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 2 q11EdgeS004G013082P08LogP2 q11EdgeS004G013082P08LogP3 q11EdgeS004G013082P08LogP2_exact hBridge19
theorem q11EdgeS004G013082P08LogP4_exact : (q11EdgeS004G013082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P08LogP4 := by
  have hBridge1 : q11EdgeS004G013082P08LogP4 = N3.frac (84706775718233398026893794976184636977249630017641225125936854549682275073777073280810144801) (1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961) := rfl
  have hBridge2 : q11EdgeS004G013082P08LogP3 = N3.frac (882955087555593599337531327123881741667276196305188403972527961948601) (249317352618058812864900841301681713172030458796698691774505448708562239929) := rfl
  have hBridge3 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt4 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge8 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge10 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge9.trans hBridge8
  have hInt11 : (249317352618058812864900841301681713172030458796698691774505448708562239929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882955087555593599337531327123881741667276196305188403972527961948601 : Int) * (95935542942211084876201 : Int) * (1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961 : Int) = (84706775718233398026893794976184636977249630017641225125936854549682275073777073280810144801 : Int) * 249317352618058812864900841301681713172030458796698691774505448708562239929 * 6293866143878658346154409 := rfl
  have hBridge15 : (q11EdgeS004G013082P08LogP3 * (q11EdgeS004G013082P08LogY ^ 2)) = N3.frac (84706775718233398026893794976184636977249630017641225125936854549682275073777073280810144801) (1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84706775718233398026893794976184636977249630017641225125936854549682275073777073280810144801 : Int) * 1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961 = (84706775718233398026893794976184636977249630017641225125936854549682275073777073280810144801 : Int) * 1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961 := rfl
  have hBridge19 : (q11EdgeS004G013082P08LogP3 * (q11EdgeS004G013082P08LogY ^ 2)) = q11EdgeS004G013082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 3 q11EdgeS004G013082P08LogP3 q11EdgeS004G013082P08LogP4 q11EdgeS004G013082P08LogP3_exact hBridge19
theorem q11EdgeS004G013082P08LogP5_exact : (q11EdgeS004G013082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P08LogP5 := by
  have hBridge1 : q11EdgeS004G013082P08LogP5 = N3.frac (8126390519412823368053516908492035542432735967450692835624551319083194324373359658504074732760525458866303968781001) (9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049) := rfl
  have hBridge2 : q11EdgeS004G013082P08LogP4 = N3.frac (84706775718233398026893794976184636977249630017641225125936854549682275073777073280810144801) (1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961) := rfl
  have hBridge3 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt4 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge8 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge10 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge9.trans hBridge8
  have hInt11 : (1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84706775718233398026893794976184636977249630017641225125936854549682275073777073280810144801 : Int) * (95935542942211084876201 : Int) * (9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049 : Int) = (8126390519412823368053516908492035542432735967450692835624551319083194324373359658504074732760525458866303968781001 : Int) * 1569170044724257545392151407463869721403480254304032484369060908083133166925838569450710684339196961 * 6293866143878658346154409 := rfl
  have hBridge15 : (q11EdgeS004G013082P08LogP4 * (q11EdgeS004G013082P08LogY ^ 2)) = N3.frac (8126390519412823368053516908492035542432735967450692835624551319083194324373359658504074732760525458866303968781001) (9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8126390519412823368053516908492035542432735967450692835624551319083194324373359658504074732760525458866303968781001 : Int) * 9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049 = (8126390519412823368053516908492035542432735967450692835624551319083194324373359658504074732760525458866303968781001 : Int) * 9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049 := rfl
  have hBridge19 : (q11EdgeS004G013082P08LogP4 * (q11EdgeS004G013082P08LogY ^ 2)) = q11EdgeS004G013082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 4 q11EdgeS004G013082P08LogP4 q11EdgeS004G013082P08LogP5 q11EdgeS004G013082P08LogP4_exact hBridge19
theorem q11EdgeS004G013082P08LogP6_exact : (q11EdgeS004G013082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P08LogP6 := by
  have hBridge1 : q11EdgeS004G013082P08LogP6 = N3.frac (779609686640305958988110478236618216721017706119982762753769939924168019234155970082008093467142344613371366709279251320305514564965857201) (62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041) := rfl
  have hBridge2 : q11EdgeS004G013082P08LogP5 = N3.frac (8126390519412823368053516908492035542432735967450692835624551319083194324373359658504074732760525458866303968781001) (9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049) := rfl
  have hBridge3 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hInt4 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge8 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge10 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge9.trans hBridge8
  have hInt11 : (9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8126390519412823368053516908492035542432735967450692835624551319083194324373359658504074732760525458866303968781001 : Int) * (95935542942211084876201 : Int) * (62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041 : Int) = (779609686640305958988110478236618216721017706119982762753769939924168019234155970082008093467142344613371366709279251320305514564965857201 : Int) * 9876146218478564692088403539714762695694439345776131500445239712522088131623428908854389814719251466742713113778617569551049 * 6293866143878658346154409 := rfl
  have hBridge15 : (q11EdgeS004G013082P08LogP5 * (q11EdgeS004G013082P08LogY ^ 2)) = N3.frac (779609686640305958988110478236618216721017706119982762753769939924168019234155970082008093467142344613371366709279251320305514564965857201) (62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (779609686640305958988110478236618216721017706119982762753769939924168019234155970082008093467142344613371366709279251320305514564965857201 : Int) * 62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041 = (779609686640305958988110478236618216721017706119982762753769939924168019234155970082008093467142344613371366709279251320305514564965857201 : Int) * 62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041 := rfl
  have hBridge19 : (q11EdgeS004G013082P08LogP5 * (q11EdgeS004G013082P08LogY ^ 2)) = q11EdgeS004G013082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08LogY ^ 2) 5 q11EdgeS004G013082P08LogP5 q11EdgeS004G013082P08LogP6 q11EdgeS004G013082P08LogP5_exact hBridge19
def q11EdgeS004G013082P08LogPositive : QI := ⟨((272886568495 : Rat) / 1099511627776), ((34110821063 : Rat) / 137438953472)⟩
theorem q11EdgeS004G013082P08LogPositive_exact : logPos q11EdgeS004G013082P08LogArgument q11EdgeS004G013082P08LogK = q11EdgeS004G013082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P08LogArgument q11EdgeS004G013082P08LogK q11EdgeS004G013082P08LogDown q11EdgeS004G013082P08LogUp q11EdgeS004G013082P08LogY q11EdgeS004G013082P08LogH0 q11EdgeS004G013082P08LogP6 q11EdgeS004G013082P08LogPositive
    q11EdgeS004G013082P08LogDown_exact q11EdgeS004G013082P08LogUp_exact q11EdgeS004G013082P08LogY_exact q11EdgeS004G013082P08LogH0_exact q11EdgeS004G013082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P08LogDown = N3.frac (1409246260877) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P08LogUp = N3.frac (704623130439) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082P08LogY = N3.frac (309734633101) (2508757888653) := rfl
  have hBridge7 : q11EdgeS004G013082P08LogH0 = N3.frac (3821814121762412274454040736867914413173749517045213092897364200882015173351423769636921858284727787012242248715507453276879468) (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865) := rfl
  have hBridge8 : q11EdgeS004G013082P08LogP6 = N3.frac (779609686640305958988110478236618216721017706119982762753769939924168019234155970082008093467142344613371366709279251320305514564965857201) (62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1409246260877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1409246260876 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2508757888653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508757888652 rfl
  have hInt15 : (0 : Int) * 2508757888653 ≤ (309734633101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309734633101 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G013082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (309734633101 : Int) * (3821814121762412274454040736867914413173749517045213092897364200882015173351423769636921858284727787012242248715507453276879468 : Int) * (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 : Int) = (1183748194784301305320721222720691154663441027626475022956926529810163030307518153824462335758827278301896525901228889569745162187180070268 : Int) * 2508757888653 * 3802316294114247406454035362790183637842359148123810627671417289321003930675020129908940078666911814695944548804767764277153865 := rfl
  have hBridge21 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0) = N3.frac (1183748194784301305320721222720691154663441027626475022956926529810163030307518153824462335758827278301896525901228889569745162187180070268) (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1183748194784301305320721222720691154663441027626475022956926529810163030307518153824462335758827278301896525901228889569745162187180070268 : Int) * (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 : Int) = (2367496389568602610641442445441382309326882055252950045913853059620326060615036307648924671517654556603793051802457779139490324374360140536 : Int) * 1 * 9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) = N3.frac (2367496389568602610641442445441382309326882055252950045913853059620326060615036307648924671517654556603793051802457779139490324374360140536) (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155942238638367384209605748339797357691283957702589537308267212186196533285303543793290457552288998097893771224969174468060723503925786100883580673837424010459773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (309734633101 : Int) * (779609686640305958988110478236618216721017706119982762753769939924168019234155970082008093467142344613371366709279251320305514564965857201 : Int) * (155942238638367384209605748339797357691283957702589537308267212186196533285303543793290457552288998097893771224969174468060723503925786100883580673837424010459773 : Int) = (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301 : Int) * 2508757888653 * 62159142316477477589477919151785553443237640675892658298204544127563482909517249299975372418003964800662813983800559130175800524247714237201761925041 := rfl
  have hBridge31 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) = N3.frac (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301) (155942238638367384209605748339797357691283957702589537308267212186196533285303543793290457552288998097893771224969174468060723503925786100883580673837424010459773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2508757888653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (309734633101 : Int) * (309734633101 : Int) * (6293866143878658346154409 : Int) = (95935542942211084876201 : Int) * 2508757888653 * 2508757888653 := rfl
  have hBridge36 : (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) = N3.frac (95935542942211084876201) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G013082P08LogY ^ 2) = (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogY) := pow_two q11EdgeS004G013082P08LogY
  have hBridge38 : (q11EdgeS004G013082P08LogY ^ 2) = N3.frac (95935542942211084876201) (6293866143878658346154409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6293866143878658346154409 - (95935542942211084876201 : Int) * 1) * (6293866143878658346154409 : Int) = (6197930600936447261278208 : Int) * 1 * 6293866143878658346154409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2)) = N3.frac (6197930600936447261278208) (6293866143878658346154409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (155942238638367384209605748339797357691283957702589537308267212186196533285303543793290457552288998097893771224969174468060723503925786100883580673837424010459773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6293866143878658346154409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (153565257147277692278903080742198770714539607519509825376550676247204980915195626128670937132068011727424552396140311485606253196624497675446769466120750682341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6197930600936447261278208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301 : Int) * 6293866143878658346154409 * (153565257147277692278903080742198770714539607519509825376550676247204980915195626128670937132068011727424552396140311485606253196624497675446769466120750682341376 : Int) = (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301 : Int) * 155942238638367384209605748339797357691283957702589537308267212186196533285303543793290457552288998097893771224969174468060723503925786100883580673837424010459773 * (6197930600936447261278208 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))) = N3.frac (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301) (153565257147277692278903080742198770714539607519509825376550676247204980915195626128670937132068011727424552396140311485606253196624497675446769466120750682341376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (153565257147277692278903080742198770714539607519509825376550676247204980915195626128670937132068011727424552396140311485606253196624497675446769466120750682341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301 : Int) * (76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688 : Int) = (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301 : Int) * 1 * 153565257147277692278903080742198770714539607519509825376550676247204980915195626128670937132068011727424552396140311485606253196624497675446769466120750682341376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2)))) = N3.frac (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301) (76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G013082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G013082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G013082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G013082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((704623130439 : Int) * 1099511627776 - (1409246260877 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G013082P08LogUp - q11EdgeS004G013082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1409246260877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1409246260877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1409246260877 : Int) = (1 : Int) * 1099511627776 * (1409246260877 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G013082P08LogUp - q11EdgeS004G013082P08LogDown) / q11EdgeS004G013082P08LogDown) = N3.frac (1) (1409246260877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2367496389568602610641442445441382309326882055252950045913853059620326060615036307648924671517654556603793051802457779139490324374360140536 : Int) * 76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688 - (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301 : Int) * 9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845) * (1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 : Int) = (349370912388758688029448431118957568007320109974686057984663278573154781626184354236306580596919325558160948707386558246130100139768270493026905957412419372388279 : Int) * 9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 * 76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) = N3.frac (349370912388758688029448431118957568007320109974686057984663278573154781626184354236306580596919325558160948707386558246130100139768270493026905957412419372388279) (1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G013082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((349370912388758688029448431118957568007320109974686057984663278573154781626184354236306580596919325558160948707386558246130100139768270493026905957412419372388279 : Int) * 1 + (0 : Int) * 1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280) * (1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 : Int) = (349370912388758688029448431118957568007320109974686057984663278573154781626184354236306580596919325558160948707386558246130100139768270493026905957412419372388279 : Int) * 1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) + ((q11EdgeS004G013082P08LogK : Rat) * L2.lo)) = N3.frac (349370912388758688029448431118957568007320109974686057984663278573154781626184354236306580596919325558160948707386558246130100139768270493026905957412419372388279) (1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4223044571550136537669834720410466194649839206786520197855143596798136975167879718538450771131870322504175190893858565854171962907173686074786160318320643764387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2367496389568602610641442445441382309326882055252950045913853059620326060615036307648924671517654556603793051802457779139490324374360140536 : Int) * 76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688 + (241472120253520747565566352197872588819097322480397503305983260746974993200169210400759509711357849107763483966357534639846798385006711408743693810301 : Int) * 9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845) * (4223044571550136537669834720410466194649839206786520197855143596798136975167879718538450771131870322504175190893858565854171962907173686074786160318320643764387840 : Int) = (1048112737192837997316232575589085002763726314694158879426833561083122503560720311960938354934841522742732209524013657974689629229687959301431456127199064436297947 : Int) * 9539090998012958694181706882245299982307543728895630836513747536593082265086577482198626288905493411088338623421013891007947727081418593845 * 76782628573638846139451540371099385357269803759754912688275338123602490457597813064335468566034005863712276198070155742803126598312248837723384733060375341170688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) = N3.frac (1048112737192837997316232575589085002763726314694158879426833561083122503560720311960938354934841522742732209524013657974689629229687959301431456127199064436297947) (4223044571550136537669834720410466194649839206786520197855143596798136975167879718538450771131870322504175190893858565854171962907173686074786160318320643764387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4223044571550136537669834720410466194649839206786520197855143596798136975167879718538450771131870322504175190893858565854171962907173686074786160318320643764387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1409246260877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1048112737192837997316232575589085002763726314694158879426833561083122503560720311960938354934841522742732209524013657974689629229687959301431456127199064436297947 : Int) * 1409246260877 + (1 : Int) * 4223044571550136537669834720410466194649839206786520197855143596798136975167879718538450771131870322504175190893858565854171962907173686074786160318320643764387840) * (603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 : Int) = (149730391027976380901124189026823636309692315639462386506119175497910137696060508647751455600529236279748094630363346319958482953672420963663939036775447938435981 : Int) * 4223044571550136537669834720410466194649839206786520197855143596798136975167879718538450771131870322504175190893858565854171962907173686074786160318320643764387840 * 1409246260877 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) + ((q11EdgeS004G013082P08LogUp - q11EdgeS004G013082P08LogDown) / q11EdgeS004G013082P08LogDown)) = N3.frac (149730391027976380901124189026823636309692315639462386506119175497910137696060508647751455600529236279748094630363346319958482953672420963663939036775447938435981) (603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G013082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((149730391027976380901124189026823636309692315639462386506119175497910137696060508647751455600529236279748094630363346319958482953672420963663939036775447938435981 : Int) * 1 + (0 : Int) * 603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120) * (603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 : Int) = (149730391027976380901124189026823636309692315639462386506119175497910137696060508647751455600529236279748094630363346319958482953672420963663939036775447938435981 : Int) * 603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) + ((q11EdgeS004G013082P08LogUp - q11EdgeS004G013082P08LogDown) / q11EdgeS004G013082P08LogDown)) + ((q11EdgeS004G013082P08LogK : Rat) * L2.hi)) = N3.frac (149730391027976380901124189026823636309692315639462386506119175497910137696060508647751455600529236279748094630363346319958482953672420963663939036775447938435981) (603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (272886568495 : Int) * 1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 ≤ (349370912388758688029448431118957568007320109974686057984663278573154781626184354236306580596919325558160948707386558246130100139768270493026905957412419372388279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898928728173843614181162778270971720604330831056978395317200520556534691270093907745072228907843423142825836795753544887479063921363016538248504431953971358203904 rfl
  have hInt114 : (349370912388758688029448431118957568007320109974686057984663278573154781626184354236306580596919325558160948707386558246130100139768270493026905957412419372388279 : Int) * 1099511627776 < ((272886568495 : Int)+1) * 1407681523850045512556611573470155398216613068928840065951714532266045658389293239512816923710623440834725063631286188618057320969057895358262053439440214588129280 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508752795676201898375448795199183677612282237871861670634514011709510967119199331767744694802780017691899226835532643730578257047694878820013549007486243229925375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) + ((q11EdgeS004G013082P08LogK : Rat) * L2.lo))) = N3.frac (272886568495) 1099511627776 := root129_rdn_cert (272886568495 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((272886568504 : Int)-1) * 603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 < (149730391027976380901124189026823636309692315639462386506119175497910137696060508647751455600529236279748094630363346319958482953672420963663939036775447938435981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201779493327513009785268613672775785794795719012929636560388336235385528992969635901248530659898354069568327589994614244708097241679770959609911762762891731664895 rfl
  have hInt118 : (149730391027976380901124189026823636309692315639462386506119175497910137696060508647751455600529236279748094630363346319958482953672420963663939036775447938435981 : Int) * 1099511627776 ≤ (272886568504 : Int) * 603292081650019505381404960058638027807119886683788599693591942399733853595411388362635824447410046072025027270551223693453137558167669439255165759760091966341120 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401512588322506495596136346385862242012324167670858963133203606164348324602441752461387293787511692002456699680556609448745040316487898479645253996997200234676224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) + ((q11EdgeS004G013082P08LogUp - q11EdgeS004G013082P08LogDown) / q11EdgeS004G013082P08LogDown)) + ((q11EdgeS004G013082P08LogK : Rat) * L2.hi))) = N3.frac (272886568504) 1099511627776 := root129_rup_cert (272886568504 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G013082P08LogPositive.lo = N3.frac (272886568495) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G013082P08LogPositive.hi = N3.frac (34110821063) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (272886568495 : Int) * 1099511627776 = (272886568495 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) + ((q11EdgeS004G013082P08LogK : Rat) * L2.lo))) = q11EdgeS004G013082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (272886568504 : Int) * 137438953472 = (34110821063 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P08LogY * q11EdgeS004G013082P08LogP6) / ((1 : Rat) - (q11EdgeS004G013082P08LogY ^ 2))))) + ((q11EdgeS004G013082P08LogUp - q11EdgeS004G013082P08LogDown) / q11EdgeS004G013082P08LogDown)) + ((q11EdgeS004G013082P08LogK : Rat) * L2.hi))) = q11EdgeS004G013082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G013082P08LogValue : QI := ⟨((272886568495 : Rat) / 1099511627776), ((34110821063 : Rat) / 137438953472)⟩
theorem q11EdgeS004G013082P08LogValue_exact : logI q11EdgeS004G013082P08LogArgument = q11EdgeS004G013082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P08LogArgument q11EdgeS004G013082P08LogK q11EdgeS004G013082P08LogPositive q11EdgeS004G013082P08LogValue q11EdgeS004G013082P08LogK_exact q11EdgeS004G013082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P08LogArgument = N3.frac (39907947961040846840980848917791574912118401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (39907947961040846840980848917791574912118401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39907947961040846840980848917791574912118400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P08LogPositive.lo = N3.frac (272886568495) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G013082P08LogPositive.hi = N3.frac (34110821063) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G013082P08LogValue.lo = N3.frac (272886568495) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G013082P08LogValue.hi = N3.frac (34110821063) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272886568495 : Int) * 1099511627776 = (272886568495 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G013082P08LogPositive.lo = q11EdgeS004G013082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34110821063 : Int) * 137438953472 = (34110821063 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G013082P08LogPositive.hi = q11EdgeS004G013082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P08AtanMagnitude : Rat := ((4969848606288152260799 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082P08AtanReduced : Rat := ((3899814456050000000000 : Rat) / 4969848606288152260799)
def q11EdgeS004G013082P08AtanRatio : Rat := ((689712005335543217603 : Rat) / 31578837793302609043196)
def q11EdgeS004G013082P08AtanDown : Rat := ((24014385033 : Rat) / 1099511627776)
def q11EdgeS004G013082P08AtanUp : Rat := ((12007192517 : Rat) / 549755813888)
def q11EdgeS004G013082P08AtanIndex : Nat := 3
theorem q11EdgeS004G013082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P08AtanArgument = q11EdgeS004G013082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P08AtanArgument = N3.frac (4969848606288152260799) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (4969848606288152260799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4969848606288152260799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P08AtanMagnitude = N3.frac (4969848606288152260799) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4969848606288152260799 : Int) * 3899814456050000000000 = (4969848606288152260799 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082P08AtanArgument = q11EdgeS004G013082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P08AtanMagnitude = q11EdgeS004G013082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P08AtanMagnitude = N3.frac (4969848606288152260799) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (4969848606288152260799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070034150238152260798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (4969848606288152260799 : Int) = (3899814456050000000000 : Int) * 1 * (4969848606288152260799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P08AtanMagnitude) = N3.frac (3899814456050000000000) (4969848606288152260799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P08AtanReduced = N3.frac (3899814456050000000000) (4969848606288152260799) := rfl
  have hInt14 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 4969848606288152260799 = (3899814456050000000000 : Int) * 4969848606288152260799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P08AtanMagnitude) = q11EdgeS004G013082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P08AtanIndex_exact : atIdx q11EdgeS004G013082P08AtanReduced = q11EdgeS004G013082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P08AtanReduced = N3.frac (3899814456050000000000) (4969848606288152260799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4969848606288152260799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4969848606288152260798 rfl
  have hInt12 : (1 : Int) * 4969848606288152260799 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26228667042111847739201 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4969848606288152260799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4969848606288152260798 rfl
  have hInt24 : (3 : Int) * 4969848606288152260799 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16288969829535543217603 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4969848606288152260799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4969848606288152260798 rfl
  have hInt36 : (5 : Int) * 4969848606288152260799 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6349272616959238696005 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G013082P08AtanIndex]
theorem q11EdgeS004G013082P08AtanRatio_exact : (q11EdgeS004G013082P08AtanReduced - (q11EdgeS004G013082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P08AtanReduced * ((q11EdgeS004G013082P08AtanIndex : Rat) / 4)) = q11EdgeS004G013082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P08AtanReduced = N3.frac (3899814456050000000000) (4969848606288152260799) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G013082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G013082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G013082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19879394425152609043196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 4 - (3 : Int) * 4969848606288152260799) * (19879394425152609043196 : Int) = (689712005335543217603 : Int) * 4969848606288152260799 * 4 := rfl
  have hBridge16 : (q11EdgeS004G013082P08AtanReduced - ((q11EdgeS004G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (689712005335543217603) (19879394425152609043196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (3 : Int) * (4969848606288152260799 : Int) = (2924860842037500000000 : Int) * 4969848606288152260799 * 4 := rfl
  have hBridge22 : (q11EdgeS004G013082P08AtanReduced * ((q11EdgeS004G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2924860842037500000000) (4969848606288152260799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4969848606288152260799 + (2924860842037500000000 : Int) * 1) * (4969848606288152260799 : Int) = (7894709448325652260799 : Int) * 1 * 4969848606288152260799 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P08AtanReduced * ((q11EdgeS004G013082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7894709448325652260799) (4969848606288152260799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19879394425152609043196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4969848606288152260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31578837793302609043196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7894709448325652260799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (689712005335543217603 : Int) * 4969848606288152260799 * (31578837793302609043196 : Int) = (689712005335543217603 : Int) * 19879394425152609043196 * (7894709448325652260799 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P08AtanReduced - ((q11EdgeS004G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P08AtanReduced * ((q11EdgeS004G013082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (689712005335543217603) (31578837793302609043196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P08AtanRatio = N3.frac (689712005335543217603) (31578837793302609043196) := rfl
  have hInt35 : (31578837793302609043196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31578837793302609043196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (689712005335543217603 : Int) * 31578837793302609043196 = (689712005335543217603 : Int) * 31578837793302609043196 := rfl
  have hBridge38 : ((q11EdgeS004G013082P08AtanReduced - ((q11EdgeS004G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P08AtanReduced * ((q11EdgeS004G013082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P08AtanDown_exact : rdn q11EdgeS004G013082P08AtanRatio = q11EdgeS004G013082P08AtanDown := by
  have hBridge1 : q11EdgeS004G013082P08AtanRatio = N3.frac (689712005335543217603) (31578837793302609043196) := rfl
  have hInt2 : 0 < (31578837793302609043196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24014385033 : Int) * 31578837793302609043196 ≤ (689712005335543217603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20111398009094634055460 rfl
  have hInt4 : (689712005335543217603 : Int) * 1099511627776 < ((24014385033 : Int)+1) * 31578837793302609043196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11467439784207974987735 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P08AtanRatio) = N3.frac (24014385033) 1099511627776 := root129_rdn_cert (24014385033 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24014385033 : Int) * 1099511627776 = (24014385033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P08AtanRatio) = q11EdgeS004G013082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P08AtanUp_exact : rup q11EdgeS004G013082P08AtanRatio = q11EdgeS004G013082P08AtanUp := by
  have hBridge1 : q11EdgeS004G013082P08AtanRatio = N3.frac (689712005335543217603) (31578837793302609043196) := rfl
  have hInt2 : 0 < (31578837793302609043196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24014385034 : Int)-1) * 31578837793302609043196 < (689712005335543217603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20111398009094634055459 rfl
  have hInt4 : (689712005335543217603 : Int) * 1099511627776 ≤ (24014385034 : Int) * 31578837793302609043196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11467439784207974987736 rfl
  have hBridge5 : (rup q11EdgeS004G013082P08AtanRatio) = N3.frac (24014385034) 1099511627776 := root129_rup_cert (24014385034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P08AtanUp = N3.frac (12007192517) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24014385034 : Int) * 549755813888 = (12007192517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P08AtanRatio) = q11EdgeS004G013082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P08AtanH0 : Rat := ((994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G013082P08AtanH1 : Rat := ((822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G013082P08AtanH2 : Rat := ((136000885289042627682343063168738988507762781310226754393585254608968703757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G013082P08AtanH3 : Rat := ((16070555608392520470105145680709962540766503212391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G013082P08AtanH4 : Rat := ((13292993799564302352068135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G013082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P08AtanP1 : Rat := ((576690688513174411089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G013082P08AtanP2 : Rat := ((332572150217799152653168454660541966165921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G013082P08AtanP3 : Rat := ((191791262289409460521994264746557686511433524536414672436297969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G013082P08AtanP4 : Rat := ((110604235100490364979521345453706099209117213746641036319729543178608723108901778241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G013082P08AtanP5 : Rat := ((63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G013082P08AtanP6 : Rat := ((36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G013082P08AtanH6_exact : hsum (-q11EdgeS004G013082P08AtanDown ^ 2) 6 0 = q11EdgeS004G013082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge8 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (-576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P08AtanH5_exact : hsum (-q11EdgeS004G013082P08AtanDown ^ 2) 5 1 = q11EdgeS004G013082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge8 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (-576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-576690688513174411089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH6)) = q11EdgeS004G013082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P08AtanDown ^ 2) 5 0 q11EdgeS004G013082P08AtanH6 q11EdgeS004G013082P08AtanH5 q11EdgeS004G013082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_134a57bdb752d8a4 : q11EdgeS004G013082P08AtanH4 = N3.frac (13292993799564302352068135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanH4_exact : hsum (-q11EdgeS004G013082P08AtanDown ^ 2) 4 2 = q11EdgeS004G013082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge8 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (-576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P08AtanH4 = N3.frac (13292993799564302352068135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_134a57bdb752d8a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-576690688513174411089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-576690688513174411089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH5) = N3.frac (-576690688513174411089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-576690688513174411089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292993799564302352068135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH5)) = N3.frac (13292993799564302352068135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292993799564302352068135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292993799564302352068135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH5)) = q11EdgeS004G013082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P08AtanDown ^ 2) 4 1 q11EdgeS004G013082P08AtanH5 q11EdgeS004G013082P08AtanH4 q11EdgeS004G013082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_214600bb50aed9e4 : q11EdgeS004G013082P08AtanH3 = N3.frac (16070555608392520470105145680709962540766503212391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanH3_exact : hsum (-q11EdgeS004G013082P08AtanDown ^ 2) 3 3 = q11EdgeS004G013082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge8 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (-576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P08AtanH3 = N3.frac (16070555608392520470105145680709962540766503212391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_214600bb50aed9e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P08AtanH4 = N3.frac (13292993799564302352068135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_134a57bdb752d8a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-576690688513174411089 : Int) * (13292993799564302352068135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-851771749630232876483925595592953635536394335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH4) = N3.frac (-851771749630232876483925595592953635536394335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-851771749630232876483925595592953635536394335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070555608392520470105145680709962540766503212391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH4)) = N3.frac (16070555608392520470105145680709962540766503212391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070555608392520470105145680709962540766503212391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070555608392520470105145680709962540766503212391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH4)) = q11EdgeS004G013082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P08AtanDown ^ 2) 3 2 q11EdgeS004G013082P08AtanH4 q11EdgeS004G013082P08AtanH3 q11EdgeS004G013082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_12ee2cc78714a382 : q11EdgeS004G013082P08AtanH2 = N3.frac (136000885289042627682343063168738988507762781310226754393585254608968703757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanH2_exact : hsum (-q11EdgeS004G013082P08AtanDown ^ 2) 2 4 = q11EdgeS004G013082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge8 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (-576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P08AtanH2 = N3.frac (136000885289042627682343063168738988507762781310226754393585254608968703757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_12ee2cc78714a382
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P08AtanH3 = N3.frac (16070555608392520470105145680709962540766503212391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_214600bb50aed9e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-576690688513174411089 : Int) * (16070555608392520470105145680709962540766503212391 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9267739778593139114168877693147442190695749839181076355684578112603799 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH3) = N3.frac (-9267739778593139114168877693147442190695749839181076355684578112603799) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9267739778593139114168877693147442190695749839181076355684578112603799 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136000885289042627682343063168738988507762781310226754393585254608968703757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH3)) = N3.frac (136000885289042627682343063168738988507762781310226754393585254608968703757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136000885289042627682343063168738988507762781310226754393585254608968703757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136000885289042627682343063168738988507762781310226754393585254608968703757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH3)) = q11EdgeS004G013082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P08AtanDown ^ 2) 2 3 q11EdgeS004G013082P08AtanH3 q11EdgeS004G013082P08AtanH2 q11EdgeS004G013082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b769ccbe1c128bb8 : q11EdgeS004G013082P08AtanH1 = N3.frac (822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanH1_exact : hsum (-q11EdgeS004G013082P08AtanDown ^ 2) 1 5 = q11EdgeS004G013082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge8 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (-576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P08AtanH1 = N3.frac (822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b769ccbe1c128bb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P08AtanH2 = N3.frac (136000885289042627682343063168738988507762781310226754393585254608968703757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_12ee2cc78714a382
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-576690688513174411089 : Int) * (136000885289042627682343063168738988507762781310226754393585254608968703757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-78430444175739246035245360556311037780247768356812912631032013766081289093364152344130176761373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH2) = N3.frac (-78430444175739246035245360556311037780247768356812912631032013766081289093364152344130176761373) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-78430444175739246035245360556311037780247768356812912631032013766081289093364152344130176761373 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH2)) = N3.frac (822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH2)) = q11EdgeS004G013082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P08AtanDown ^ 2) 1 4 q11EdgeS004G013082P08AtanH2 q11EdgeS004G013082P08AtanH1 q11EdgeS004G013082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5af12b0b7b414a7c : q11EdgeS004G013082P08AtanH0 = N3.frac (994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanH0_exact : hsum (-q11EdgeS004G013082P08AtanDown ^ 2) 0 6 = q11EdgeS004G013082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge8 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (-576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P08AtanH0 = N3.frac (994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5af12b0b7b414a7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P08AtanH1 = N3.frac (822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b769ccbe1c128bb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-576690688513174411089 : Int) * (822119717497023163983977620793608631008700497802240877691717922970256350558266519301808012940297641 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-158036261974538242753682262133379486000553698032184720564202254031205987050927823821541900016621442668881847078850313683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH1) = N3.frac (-158036261974538242753682262133379486000553698032184720564202254031205987050927823821541900016621442668881847078850313683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-158036261974538242753682262133379486000553698032184720564202254031205987050927823821541900016621442668881847078850313683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH1)) = N3.frac (994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P08AtanDown ^ 2)) * q11EdgeS004G013082P08AtanH1)) = q11EdgeS004G013082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P08AtanDown ^ 2) 0 5 q11EdgeS004G013082P08AtanH1 q11EdgeS004G013082P08AtanH0 q11EdgeS004G013082P08AtanH1_exact hBridge33
theorem q11EdgeS004G013082P08AtanP0_exact : (q11EdgeS004G013082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb6573693617be6a : q11EdgeS004G013082P08AtanP1 = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanP1_exact : (q11EdgeS004G013082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P08AtanP1 = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb6573693617be6a
  have hBridge2 : q11EdgeS004G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge10 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (576690688513174411089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P08AtanP0 * (q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (576690688513174411089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (576690688513174411089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P08AtanP0 * (q11EdgeS004G013082P08AtanDown ^ 2)) = q11EdgeS004G013082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08AtanDown ^ 2) 0 q11EdgeS004G013082P08AtanP0 q11EdgeS004G013082P08AtanP1 q11EdgeS004G013082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b5396d591bd8aee5 : q11EdgeS004G013082P08AtanP2 = N3.frac (332572150217799152653168454660541966165921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanP2_exact : (q11EdgeS004G013082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P08AtanP2 = N3.frac (332572150217799152653168454660541966165921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5396d591bd8aee5
  have hBridge2 : q11EdgeS004G013082P08AtanP1 = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb6573693617be6a
  have hBridge3 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge10 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (576690688513174411089 : Int) * (576690688513174411089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (332572150217799152653168454660541966165921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P08AtanP1 * (q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (332572150217799152653168454660541966165921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332572150217799152653168454660541966165921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (332572150217799152653168454660541966165921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P08AtanP1 * (q11EdgeS004G013082P08AtanDown ^ 2)) = q11EdgeS004G013082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08AtanDown ^ 2) 1 q11EdgeS004G013082P08AtanP1 q11EdgeS004G013082P08AtanP2 q11EdgeS004G013082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1894693068c4055 : q11EdgeS004G013082P08AtanP3 = N3.frac (191791262289409460521994264746557686511433524536414672436297969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanP3_exact : (q11EdgeS004G013082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P08AtanP3 = N3.frac (191791262289409460521994264746557686511433524536414672436297969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1894693068c4055
  have hBridge2 : q11EdgeS004G013082P08AtanP2 = N3.frac (332572150217799152653168454660541966165921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5396d591bd8aee5
  have hBridge3 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge10 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (332572150217799152653168454660541966165921 : Int) * (576690688513174411089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (191791262289409460521994264746557686511433524536414672436297969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P08AtanP2 * (q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (191791262289409460521994264746557686511433524536414672436297969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191791262289409460521994264746557686511433524536414672436297969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (191791262289409460521994264746557686511433524536414672436297969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P08AtanP2 * (q11EdgeS004G013082P08AtanDown ^ 2)) = q11EdgeS004G013082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08AtanDown ^ 2) 2 q11EdgeS004G013082P08AtanP2 q11EdgeS004G013082P08AtanP3 q11EdgeS004G013082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e8e27d07d8696fca : q11EdgeS004G013082P08AtanP4 = N3.frac (110604235100490364979521345453706099209117213746641036319729543178608723108901778241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanP4_exact : (q11EdgeS004G013082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P08AtanP4 = N3.frac (110604235100490364979521345453706099209117213746641036319729543178608723108901778241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8e27d07d8696fca
  have hBridge2 : q11EdgeS004G013082P08AtanP3 = N3.frac (191791262289409460521994264746557686511433524536414672436297969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1894693068c4055
  have hBridge3 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge10 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (191791262289409460521994264746557686511433524536414672436297969 : Int) * (576690688513174411089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (110604235100490364979521345453706099209117213746641036319729543178608723108901778241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P08AtanP3 * (q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (110604235100490364979521345453706099209117213746641036319729543178608723108901778241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110604235100490364979521345453706099209117213746641036319729543178608723108901778241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (110604235100490364979521345453706099209117213746641036319729543178608723108901778241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P08AtanP3 * (q11EdgeS004G013082P08AtanDown ^ 2)) = q11EdgeS004G013082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08AtanDown ^ 2) 3 q11EdgeS004G013082P08AtanP3 q11EdgeS004G013082P08AtanP4 q11EdgeS004G013082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_67d44975ec10f511 : q11EdgeS004G013082P08AtanP5 = N3.frac (63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanP5_exact : (q11EdgeS004G013082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P08AtanP5 = N3.frac (63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67d44975ec10f511
  have hBridge2 : q11EdgeS004G013082P08AtanP4 = N3.frac (110604235100490364979521345453706099209117213746641036319729543178608723108901778241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8e27d07d8696fca
  have hBridge3 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge10 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110604235100490364979521345453706099209117213746641036319729543178608723108901778241 : Int) * (576690688513174411089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P08AtanP4 * (q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P08AtanP4 * (q11EdgeS004G013082P08AtanDown ^ 2)) = q11EdgeS004G013082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08AtanDown ^ 2) 4 q11EdgeS004G013082P08AtanP4 q11EdgeS004G013082P08AtanP5 q11EdgeS004G013082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec7602e54278f3a4 : q11EdgeS004G013082P08AtanP6 = N3.frac (36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanP6_exact : (q11EdgeS004G013082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P08AtanP6 = N3.frac (36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec7602e54278f3a4
  have hBridge2 : q11EdgeS004G013082P08AtanP5 = N3.frac (63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67d44975ec10f511
  have hBridge3 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24014385033 : Int) * (24014385033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (576690688513174411089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P08AtanDown ^ 2) = (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanDown) := pow_two q11EdgeS004G013082P08AtanDown
  have hBridge10 : (q11EdgeS004G013082P08AtanDown ^ 2) = N3.frac (576690688513174411089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63784432492574800929054716403867978501012616842319611748262867294855439644911594041994655070370049314449 : Int) * (576690688513174411089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P08AtanP5 * (q11EdgeS004G013082P08AtanDown ^ 2)) = N3.frac (36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P08AtanP5 * (q11EdgeS004G013082P08AtanDown ^ 2)) = q11EdgeS004G013082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P08AtanDown ^ 2) 5 q11EdgeS004G013082P08AtanP5 q11EdgeS004G013082P08AtanP6 q11EdgeS004G013082P08AtanP5_exact hBridge19
def q11EdgeS004G013082P08AtanSeries : QI := ⟨((375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303 : Rat) / (5005 * 2 ^ 520)), ((375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G013082P08AtanShifted : QI := ⟨((1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G013082P08AtanPositive : QI := ⟨((1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G013082P08AtanValue : QI := ⟨((995561306953 : Rat) / 1099511627776), ((995561306955 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2bcdbd3bb79327d9 : q11EdgeS004G013082P08AtanSeries.lo = N3.frac (375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a47921b9759d1577 : q11EdgeS004G013082P08AtanSeries.hi = N3.frac (375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanSeries_exact : atser q11EdgeS004G013082P08AtanRatio = q11EdgeS004G013082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P08AtanRatio q11EdgeS004G013082P08AtanDown q11EdgeS004G013082P08AtanUp q11EdgeS004G013082P08AtanH0 q11EdgeS004G013082P08AtanP6 q11EdgeS004G013082P08AtanSeries
    q11EdgeS004G013082P08AtanDown_exact q11EdgeS004G013082P08AtanUp_exact q11EdgeS004G013082P08AtanH0_exact q11EdgeS004G013082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P08AtanDown = N3.frac (24014385033) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P08AtanUp = N3.frac (12007192517) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082P08AtanH0 = N3.frac (994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5af12b0b7b414a7c
  have hBridge7 : q11EdgeS004G013082P08AtanP6 = N3.frac (36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec7602e54278f3a4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24014385033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24014385033 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24014385033 : Int) * (994008166801485268774775198959026192130936176541218867719239650014118128489432932108591919112836443660153839362428934636077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (23870494843517355320634943785821235768564136094209692084534115497439196623490609103485874913048046130809346098462599670450742810635541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanH0) = N3.frac (23870494843517355320634943785821235768564136094209692084534115497439196623490609103485874913048046130809346098462599670450742810635541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24014385033 : Int) * (36783888290565055420262753424640574542931032452439747053214765276752804992170541626420289072823240404366360061158253753524961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (883342456420489421997173390768058106708283801677106345969026513796660663044747937017010867277939871421176384901367733583065894430308713 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanP6) = N3.frac (883342456420489421997173390768058106708283801677106345969026513796660663044747937017010867277939871421176384901367733583065894430308713) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (883342456420489421997173390768058106708283801677106345969026513796660663044747937017010867277939871421176384901367733583065894430308713 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (883342456420489421997173390768058106708283801677106345969026513796660663044747937017010867277939871421176384901367733583065894430308713 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanP6) / (13 : Rat)) = N3.frac (883342456420489421997173390768058106708283801677106345969026513796660663044747937017010867277939871421176384901367733583065894430308713) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23870494843517355320634943785821235768564136094209692084534115497439196623490609103485874913048046130809346098462599670450742810635541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (883342456420489421997173390768058106708283801677106345969026513796660663044747937017010867277939871421176384901367733583065894430308713 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanH0) - ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanP6) / (13 : Rat))) = N3.frac (375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23870494843517355320634943785821235768564136094209692084534115497439196623490609103485874913048046130809346098462599670450742810635541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (883342456420489421997173390768058106708283801677106345969026513796660663044747937017010867277939871421176384901367733583065894430308713 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (375149548062977976174092303043556506287580051112647626072734661598305383599513534506648610852410952876836344465868792957423423722770741260038108923270140270313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanH0) + ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanP6) / (13 : Rat))) = N3.frac (375149548062977976174092303043556506287580051112647626072734661598305383599513534506648610852410952876836344465868792957423423722770741260038108923270140270313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12007192517 : Int) * 1099511627776 - (24014385033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G013082P08AtanUp - q11EdgeS004G013082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((375149548062977976174092303043556506287580051112647626072734661598305383599513534506648610852410952876836344465868792957423423722770741260038108923270140270313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanH0) + ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P08AtanUp - q11EdgeS004G013082P08AtanDown)) = N3.frac (375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082P08AtanSeries.lo = N3.frac (375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bcdbd3bb79327d9
  have hBridge52 : q11EdgeS004G013082P08AtanSeries.hi = N3.frac (375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a47921b9759d1577
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanH0) - ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanP6) / (13 : Rat))) = q11EdgeS004G013082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanH0) + ((q11EdgeS004G013082P08AtanDown * q11EdgeS004G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P08AtanUp - q11EdgeS004G013082P08AtanDown)) = q11EdgeS004G013082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1d26eaf14af1f3a2 : q11EdgeS004G013082P08AtanShifted.lo = N3.frac (1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_739e320c9be610f0 : q11EdgeS004G013082P08AtanShifted.hi = N3.frac (1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanShifted_exact : atanS q11EdgeS004G013082P08AtanReduced = q11EdgeS004G013082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P08AtanReduced q11EdgeS004G013082P08AtanRatio q11EdgeS004G013082P08AtanIndex q11EdgeS004G013082P08AtanSeries q11EdgeS004G013082P08AtanShifted
    q11EdgeS004G013082P08AtanIndex_exact q11EdgeS004G013082P08AtanRatio_exact q11EdgeS004G013082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P08AtanSeries.lo = N3.frac (375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bcdbd3bb79327d9
  have hBridge9 : q11EdgeS004G013082P08AtanSeries.hi = N3.frac (375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a47921b9759d1577
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (375149548062977976173412129352112729432642227601756221330569283071014011713117384091025182141866496965333246098064779256429117906396688105179148184558802561303 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G013082P08AtanSeries.lo) = N3.frac (1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (375149548078602327668423844161621400422694848472919359776772842208355464182438520059441537781113084922669121781523726747686063870362458378312946791228122601193 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G013082P08AtanSeries.hi) = N3.frac (1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P08AtanShifted.lo = N3.frac (1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d26eaf14af1f3a2
  have hBridge21 : q11EdgeS004G013082P08AtanShifted.hi = N3.frac (1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_739e320c9be610f0
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G013082P08AtanSeries.lo) = q11EdgeS004G013082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G013082P08AtanSeries.hi) = q11EdgeS004G013082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_312cb66c3f1b947d : q11EdgeS004G013082P08AtanPositive.lo = N3.frac (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e2841043688f83b : q11EdgeS004G013082P08AtanPositive.hi = N3.frac (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P08AtanPositive_exact : atanP q11EdgeS004G013082P08AtanMagnitude = q11EdgeS004G013082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P08AtanMagnitude q11EdgeS004G013082P08AtanReduced q11EdgeS004G013082P08AtanShifted q11EdgeS004G013082P08AtanPositive
    q11EdgeS004G013082P08AtanReduced_exact q11EdgeS004G013082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P08AtanMagnitude = N3.frac (4969848606288152260799) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (4969848606288152260799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070034150238152260798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P08AtanShifted.lo = N3.frac (1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d26eaf14af1f3a2
  have hBridge24 : q11EdgeS004G013082P08AtanShifted.hi = N3.frac (1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_739e320c9be610f0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1090045506971590066265062481821140563250408706352336335818419520088806217234437360031085850267814850455209540604053532430089585648482091132751023495750440074243560459243432089 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P08AtanShifted.hi) = N3.frac (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1090045506970100011990294523089109168120080067548771851701634440039677677743133841661885317597250273140091458444609273023514608729000532226160399985233452183901709558040418151 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P08AtanShifted.lo) = N3.frac (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P08AtanPositive.lo = N3.frac (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_312cb66c3f1b947d
  have hBridge46 : q11EdgeS004G013082P08AtanPositive.hi = N3.frac (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e2841043688f83b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P08AtanShifted.hi) = q11EdgeS004G013082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P08AtanShifted.lo) = q11EdgeS004G013082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P08AtanValue_exact : atanI q11EdgeS004G013082P08AtanArgument = q11EdgeS004G013082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P08AtanArgument q11EdgeS004G013082P08AtanMagnitude q11EdgeS004G013082P08AtanPositive q11EdgeS004G013082P08AtanValue
    q11EdgeS004G013082P08AtanMagnitude_exact q11EdgeS004G013082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P08AtanArgument = N3.frac (4969848606288152260799) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (4969848606288152260799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4969848606288152260799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P08AtanPositive.lo = N3.frac (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_312cb66c3f1b947d
  have hBridge10 : q11EdgeS004G013082P08AtanPositive.hi = N3.frac (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e2841043688f83b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (995561306953 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 841764073407220653560600636284202466804211541743259670633577206667298528615978367668065903969330907456041766187534745742700162403034415407660742686971128015890961025441202176 rfl
  have hInt13 : (1483440379524020703731934032386125931963972717417877726169111849541484577674973934703203699476617077487754551173485700282158104958154808356927173390762331497254763955439458151 : Int) * 1099511627776 < ((995561306953 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 796567925844798352381000806978010908880217802301294256502810123064816436484561247051010777239784123197977019218309069797413074498181223815530185371511559984109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P08AtanPositive.lo) = N3.frac (995561306953) 1099511627776 := root129_rdn_cert (995561306953 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((995561306955 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 841764084286732534439110602292568500244660921383900423105409482743526698079932209832034703809821539163875308457885263019694676937968915334878213216132160886401430671016853503 rfl
  have hInt17 : (1483440379525510758014893651114417422124009363437753277164319076310835886801959389721064806972684352876468016738975534842003175804665586341218363085785397583712569496934885529 : Int) * 1099511627776 ≤ (995561306955 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 796567914965286471502490840969644875439768422660653504030977846988588267020607404887041977399293491490143476947958552520418559963246723888312714842350527113598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G013082P08AtanPositive.hi) = N3.frac (995561306955) 1099511627776 := root129_rup_cert (995561306955 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P08AtanValue.lo = N3.frac (995561306953) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082P08AtanValue.hi = N3.frac (995561306955) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995561306953 : Int) * 1099511627776 = (995561306953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P08AtanPositive.lo) = q11EdgeS004G013082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (995561306955 : Int) * 1099511627776 = (995561306955 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P08AtanPositive.hi) = q11EdgeS004G013082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P08 : EV := ⟨⟨((-20246312587 : Rat) / 137438953472), ((-161970500689 : Rat) / 1099511627776)⟩, ⟨((272886568495 : Rat) / 2199023255552), ((34110821063 : Rat) / 274877906944)⟩, ⟨((995561306953 : Rat) / 1099511627776), ((995561306955 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082P08AtU_exact : edge q11EdgeS004G013082P08U q11EdgeS004G013082Y = q11EdgeS004G013082P08 := by
  refine q11Edge082_exact q11EdgeS004G013082P08U q11EdgeS004G013082Y q11EdgeS004G013082P08LogArgument q11EdgeS004G013082P08AtanArgument q11EdgeS004G013082P08LogValue q11EdgeS004G013082P08AtanValue q11EdgeS004G013082P08
    q11EdgeS004G013082P08LogArgument_exact q11EdgeS004G013082P08AtanArgument_exact q11EdgeS004G013082P08LogValue_exact q11EdgeS004G013082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P08U = N3.frac (4969848606288152260799) (5580025277611661005000) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (5580025277611661005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5580025277611661004999 rfl
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (4969848606288152260799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4969848606288152260799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P08LogValue.lo = N3.frac (272886568495) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G013082P08LogValue.hi = N3.frac (34110821063) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272886568495 : Int) * (2199023255552 : Int) = (272886568495 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.lo) = N3.frac (272886568495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (34110821063 : Int) * (274877906944 : Int) = (34110821063 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.hi) = N3.frac (34110821063) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P08AtanValue.lo = N3.frac (995561306953) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082P08AtanValue.hi = N3.frac (995561306955) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272886568495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1926136687057 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1926136687057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4969848606288152260799 : Int) * (-1926136687057 : Int) * (12270605352036047362413308149760000 : Int) = (-9572607729690710333525370511778543 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.lo) - (1 : Rat))) = N3.frac (-9572607729690710333525370511778543) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (995561306953 : Int) * (9586410431278162001885396992 : Int) = (6066413088655219965493203125 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P08AtanValue.lo) = N3.frac (6066413088655219965493203125) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9572607729690710333525370511778543 : Int) * 9586410431278162001885396992 + (6066413088655219965493203125 : Int) * 12270605352036047362413308149760000) * (12270605352036047362413308149760000 : Int) = (-1807598976212028777694070511778543 : Int) * 12270605352036047362413308149760000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P08AtanValue.lo)) = N3.frac (-1807598976212028777694070511778543) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((34110821063 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-240767085881 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.hi) - (1 : Rat)) = N3.frac (-240767085881) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1533825669004505920301663518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4969848606288152260799 : Int) * (-240767085881 : Int) * (1533825669004505920301663518720000 : Int) = (-1196575966205747712008597142678919 : Int) * 5580025277611661005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1196575966205747712008597142678919) (1533825669004505920301663518720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (995561306955 : Int) * (9586410431278162001885396992 : Int) = (6066413088667406885668359375 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P08AtanValue.hi) = N3.frac (6066413088667406885668359375) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1533825669004505920301663518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1533825669004505920301663518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1196575966205747712008597142678919 : Int) * 9586410431278162001885396992 + (6066413088667406885668359375 : Int) * 1533825669004505920301663518720000) * (1533825669004505920301663518720000 : Int) = (-225949872018962610301659642678919 : Int) * 1533825669004505920301663518720000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P08AtanValue.hi)) = N3.frac (-225949872018962610301659642678919) (1533825669004505920301663518720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12270605352036047362413308149760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-161970500696 : Int) * 12270605352036047362413308149760000 ≤ (-1807598976212028777694070511778543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11177070457090583761417357473349632 rfl
  have hInt80 : (-1807598976212028777694070511778543 : Int) * 1099511627776 < ((-161970500696 : Int)+1) * 12270605352036047362413308149760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093534894945463600995950676410367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P08AtanValue.lo))) = N3.frac (-161970500696) 1099511627776 := root129_rdn_cert (-161970500696 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1533825669004505920301663518720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-161970500689 : Int)-1) * 1533825669004505920301663518720000 < (-225949872018962610301659642678919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485582585669935850760836906745855 rfl
  have hInt84 : (-225949872018962610301659642678919 : Int) * 1099511627776 ≤ (-161970500689 : Int) * 1533825669004505920301663518720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048243083334570069540826611974144 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P08AtanValue.hi))) = N3.frac (-161970500689) 1099511627776 := root129_rup_cert (-161970500689 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P08.g.lo = N3.frac (-20246312587) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-161970500696 : Int) * 137438953472 = (-20246312587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P08AtanValue.lo))) = q11EdgeS004G013082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P08.g.hi = N3.frac (-161970500689) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-161970500689 : Int) * 1099511627776 = (-161970500689 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P08AtanValue.hi))) = q11EdgeS004G013082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P08.l.lo = N3.frac (272886568495) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272886568495 : Int) * 2199023255552 = (272886568495 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.lo) = q11EdgeS004G013082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P08.l.hi = N3.frac (34110821063) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (34110821063 : Int) * 274877906944 = (34110821063 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P08LogValue.hi) = q11EdgeS004G013082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P08.a.lo = N3.frac (995561306953) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (995561306953 : Int) * 1099511627776 = (995561306953 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082P08AtanValue.lo = q11EdgeS004G013082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P08.a.hi = N3.frac (995561306955) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (995561306955 : Int) * 1099511627776 = (995561306955 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082P08AtanValue.hi = q11EdgeS004G013082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P08_exact : edge (q11EdgeS004G013082X - pinnedEdge 8) q11EdgeS004G013082Y = q11EdgeS004G013082P08 := by
  rw [q11EdgeS004G013082P08U_exact]
  exact q11EdgeS004G013082P08AtU_exact

end Li2Lean.P0.Q11Data
end
