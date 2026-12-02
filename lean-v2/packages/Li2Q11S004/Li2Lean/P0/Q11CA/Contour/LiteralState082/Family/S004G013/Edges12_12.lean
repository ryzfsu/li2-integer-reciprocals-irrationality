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
def q11EdgeS004G013082F03U : Rat := ((31474968674943542034549 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082F03LogArgument : Rat := ((1005882205880293787618556773007012866309633401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082F03AtanArgument : Rat := ((31474968674943542034549 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082F03U_exact : q11EdgeS004G013082X + frequencyEdge 3 = q11EdgeS004G013082F03U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 2 + (7 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (31474968674943542034549 : Int) * 5580025277611661005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G013082X + frequencyEdge 3) = N3.frac (31474968674943542034549) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082F03U = N3.frac (31474968674943542034549) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31474968674943542034549 : Int) * 5580025277611661005000 = (31474968674943542034549 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X + frequencyEdge 3) = q11EdgeS004G013082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082F03LogArgument_exact : q11EdgeS004G013082F03U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082F03LogArgument := by
  have hBridge1 : q11EdgeS004G013082F03U = N3.frac (31474968674943542034549) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31474968674943542034549 : Int) * (31474968674943542034549 : Int) * (31136682098785094467084575955037610025000000 : Int) = (990673653088677230236954273007012866309633401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082F03U * q11EdgeS004G013082F03U) = N3.frac (990673653088677230236954273007012866309633401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03U ^ 2) = (q11EdgeS004G013082F03U * q11EdgeS004G013082F03U) := pow_two q11EdgeS004G013082F03U
  have hBridge8 : (q11EdgeS004G013082F03U ^ 2) = N3.frac (990673653088677230236954273007012866309633401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((990673653088677230236954273007012866309633401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (1005882205880293787618556773007012866309633401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082F03U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (1005882205880293787618556773007012866309633401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082F03LogArgument = N3.frac (1005882205880293787618556773007012866309633401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1005882205880293787618556773007012866309633401 : Int) * 31136682098785094467084575955037610025000000 = (1005882205880293787618556773007012866309633401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082F03U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082F03AtanArgument_exact : q11EdgeS004G013082F03U / q11EdgeS004G013082Y = q11EdgeS004G013082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G013082F03U = N3.frac (31474968674943542034549) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31474968674943542034549 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (31474968674943542034549 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082F03U / q11EdgeS004G013082Y) = N3.frac (31474968674943542034549) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082F03AtanArgument = N3.frac (31474968674943542034549) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31474968674943542034549 : Int) * 3899814456050000000000 = (31474968674943542034549 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082F03U / q11EdgeS004G013082Y) = q11EdgeS004G013082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082F03LogK : Int := 5
def q11EdgeS004G013082F03LogDown : Rat := ((277501062199 : Rat) / 274877906944)
def q11EdgeS004G013082F03LogUp : Rat := ((1110004248797 : Rat) / 1099511627776)
def q11EdgeS004G013082F03LogY : Rat := ((2623155255 : Rat) / 552378969143)
theorem q11EdgeS004G013082F03LogK_exact : logRed q11EdgeS004G013082F03LogArgument = q11EdgeS004G013082F03LogK := by
  have hBridge1 : q11EdgeS004G013082F03LogArgument = N3.frac (1005882205880293787618556773007012866309633401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11588878147425473779745706598468879043073399 : Int) * 1005882205880293787618556773007012866309633401 + (374383059750130156870748546976995622361118641 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082F03LogArgument.num = (1005882205880293787618556773007012866309633401 : Int) ∧ q11EdgeS004G013082F03LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (-11588878147425473779745706598468879043073399) (374383059750130156870748546976995622361118641) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1005882205880293787618556773007012866309633401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1005882205880293787618556773007012866309633401 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1005882205880293787618556773007012866309633401 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (996373827161123022946706430561203520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1005882205880293787618556773007012866309633401 : Int) * 1 * (996373827161123022946706430561203520800000000 : Int) = (1005882205880293787618556773007012866309633401 : Int) * 31136682098785094467084575955037610025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082F03LogArgument / pow2z (5 : Int)) = N3.frac (1005882205880293787618556773007012866309633401) (996373827161123022946706430561203520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (996373827161123022946706430561203520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996373827161123022946706430561203520799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1005882205880293787618556773007012866309633401 : Int) * 3 ≤ (4 : Int) * 996373827161123022946706430561203520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 967848691003610728931155403223775484271099797 rfl
  have hBridge42 : (q11EdgeS004G013082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (996373827161123022946706430561203520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996373827161123022946706430561203520799999999 rfl
  have hInt45 : (2 : Int) * 996373827161123022946706430561203520800000000 ≤ (1005882205880293787618556773007012866309633401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1024898963318635316962257457898631557328900203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G013082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1005882205880293787618556773007012866309633401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G013082F03LogDown_exact : rdn (q11EdgeS004G013082F03LogArgument / pow2z q11EdgeS004G013082F03LogK) = q11EdgeS004G013082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogArgument = N3.frac (1005882205880293787618556773007012866309633401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996373827161123022946706430561203520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1005882205880293787618556773007012866309633401 : Int) * 1 * (996373827161123022946706430561203520800000000 : Int) = (1005882205880293787618556773007012866309633401 : Int) * 31136682098785094467084575955037610025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F03LogArgument / pow2z q11EdgeS004G013082F03LogK) = N3.frac (1005882205880293787618556773007012866309633401) (996373827161123022946706430561203520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (996373827161123022946706430561203520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1110004248796 : Int) * 996373827161123022946706430561203520800000000 ≤ (1005882205880293787618556773007012866309633401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377479083880250275379204092206129806528946176 rfl
  have hInt18 : (1005882205880293787618556773007012866309633401 : Int) * 1099511627776 < ((1110004248796 : Int)+1) * 996373827161123022946706430561203520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618894743280872747567502338355073714271053823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082F03LogArgument / pow2z q11EdgeS004G013082F03LogK)) = N3.frac (1110004248796) 1099511627776 := root129_rdn_cert (1110004248796 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F03LogDown = N3.frac (277501062199) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1110004248796 : Int) * 274877906944 = (277501062199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082F03LogArgument / pow2z q11EdgeS004G013082F03LogK)) = q11EdgeS004G013082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F03LogUp_exact : rup (q11EdgeS004G013082F03LogArgument / pow2z q11EdgeS004G013082F03LogK) = q11EdgeS004G013082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogArgument = N3.frac (1005882205880293787618556773007012866309633401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996373827161123022946706430561203520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1005882205880293787618556773007012866309633401 : Int) * 1 * (996373827161123022946706430561203520800000000 : Int) = (1005882205880293787618556773007012866309633401 : Int) * 31136682098785094467084575955037610025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F03LogArgument / pow2z q11EdgeS004G013082F03LogK) = N3.frac (1005882205880293787618556773007012866309633401) (996373827161123022946706430561203520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (996373827161123022946706430561203520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1110004248797 : Int)-1) * 996373827161123022946706430561203520800000000 < (1005882205880293787618556773007012866309633401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377479083880250275379204092206129806528946175 rfl
  have hInt18 : (1005882205880293787618556773007012866309633401 : Int) * 1099511627776 ≤ (1110004248797 : Int) * 996373827161123022946706430561203520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618894743280872747567502338355073714271053824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082F03LogArgument / pow2z q11EdgeS004G013082F03LogK)) = N3.frac (1110004248797) 1099511627776 := root129_rup_cert (1110004248797 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F03LogUp = N3.frac (1110004248797) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1110004248797 : Int) * 1099511627776 = (1110004248797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082F03LogArgument / pow2z q11EdgeS004G013082F03LogK)) = q11EdgeS004G013082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F03LogY_exact : logCoordinate q11EdgeS004G013082F03LogDown = q11EdgeS004G013082F03LogY := by
  have hBridge1 : q11EdgeS004G013082F03LogDown = N3.frac (277501062199) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((277501062199 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (2623155255 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082F03LogDown - (1 : Rat)) = N3.frac (2623155255) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((277501062199 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (552378969143 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082F03LogDown + (1 : Rat)) = N3.frac (552378969143) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2623155255 : Int) * 274877906944 * (552378969143 : Int) = (2623155255 : Int) * 274877906944 * (552378969143 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082F03LogDown - (1 : Rat)) / (q11EdgeS004G013082F03LogDown + (1 : Rat))) = N3.frac (2623155255) (552378969143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082F03LogDown = ((q11EdgeS004G013082F03LogDown - (1 : Rat)) / (q11EdgeS004G013082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082F03LogDown = N3.frac (2623155255) (552378969143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt23 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2623155255 : Int) * 552378969143 = (2623155255 : Int) * 552378969143 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082F03LogDown = q11EdgeS004G013082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082F03LogH0 : Rat := ((29091579538617225435427165737162128056658512576353302398695028492037545918981078671845731884084940956552574912869876164 : Rat) / 29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739)
def q11EdgeS004G013082F03LogH1 : Rat := ((95344499513480459093779834007072692433305921488063763210378840988679643924332515160906582512171 : Rat) / 286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633)
def q11EdgeS004G013082F03LogH2 : Rat := ((312480191607474987072612284798862357593193304924151882099325784638498464 : Rat) / 1562375790611184018338712988406196673246774777684773400062983023609946695)
def q11EdgeS004G013082F03LogH3 : Rat := ((1024115274572385945453644636685827702464244373911 : Rat) / 7168681181116501773828864748613152035015312007277)
def q11EdgeS004G013082F03LogH4 : Rat := ((3356409709557743314734164 : Rat) / 30207130029596851269290451)
def q11EdgeS004G013082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F03LogP1 : Rat := ((6880943491834115025 : Rat) / 305122525551483346154449)
def q11EdgeS004G013082F03LogP2 : Rat := ((47347383337814263785733852424930750625 : Rat) / 93099755598915607452322918813157818636562493601)
def q11EdgeS004G013082F03LogP3 : Rat := ((325794669233708076399907898584675801597605355555840640625 : Rat) / 28406832556566982151612963425567212240850450503359516364781509520180849)
def q11EdgeS004G013082F03LogP4 : Rat := ((2241774708937931774770818110754724156173904293365183974231457826725937890625 : Rat) / 8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201)
def q11EdgeS004G013082F03LogP5 : Rat := ((15425525093624779136001469581703891597647923719883217237513369225046519970292315023662119140625 : Rat) / 2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249)
def q11EdgeS004G013082F03LogP6 : Rat := ((106142166501101251841288875874305229778384752712564318765415101737712460670768327060572743287219911520410400390625 : Rat) / 806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801)
theorem q11EdgeS004G013082F03LogH6_exact : hsum (q11EdgeS004G013082F03LogY ^ 2) 6 0 = q11EdgeS004G013082F03LogH6 := by
  have hBridge1 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt2 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge6 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge8 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082F03LogH5_exact : hsum (q11EdgeS004G013082F03LogY ^ 2) 5 1 = q11EdgeS004G013082F03LogH5 := by
  have hBridge1 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt2 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge6 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge8 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6880943491834115025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305122525551483346154449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH6)) = q11EdgeS004G013082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 5 0 q11EdgeS004G013082F03LogH6 q11EdgeS004G013082F03LogH5 q11EdgeS004G013082F03LogH6_exact hBridge32
theorem q11EdgeS004G013082F03LogH4_exact : hsum (q11EdgeS004G013082F03LogY ^ 2) 4 2 = q11EdgeS004G013082F03LogH4 := by
  have hBridge1 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt2 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge6 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge8 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogH4 = N3.frac (3356409709557743314734164) (30207130029596851269290451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3356347781066316807698939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6880943491834115025 : Int) * (1 : Int) * (3356347781066316807698939 : Int) = (6880943491834115025 : Int) * 305122525551483346154449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH5) = N3.frac (6880943491834115025) (3356347781066316807698939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3356347781066316807698939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30207130029596851269290451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3356347781066316807698939 + (6880943491834115025 : Int) * 9) * (30207130029596851269290451 : Int) = (3356409709557743314734164 : Int) * 9 * 3356347781066316807698939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH5)) = N3.frac (3356409709557743314734164) (30207130029596851269290451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30207130029596851269290451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30207130029596851269290451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3356409709557743314734164 : Int) * 30207130029596851269290451 = (3356409709557743314734164 : Int) * 30207130029596851269290451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH5)) = q11EdgeS004G013082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 4 1 q11EdgeS004G013082F03LogH5 q11EdgeS004G013082F03LogH4 q11EdgeS004G013082F03LogH5_exact hBridge32
theorem q11EdgeS004G013082F03LogH3_exact : hsum (q11EdgeS004G013082F03LogY ^ 2) 3 3 = q11EdgeS004G013082F03LogH3 := by
  have hBridge1 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt2 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge6 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge8 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogH3 = N3.frac (1024115274572385945453644636685827702464244373911) (7168681181116501773828864748613152035015312007277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F03LogH4 = N3.frac (3356409709557743314734164) (30207130029596851269290451) := rfl
  have hInt19 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30207130029596851269290451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1024097311588071681975552106944736005002187429611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6880943491834115025 : Int) * (3356409709557743314734164 : Int) * (1024097311588071681975552106944736005002187429611 : Int) = (2566140616323354013218534441671066008134900 : Int) * 305122525551483346154449 * 30207130029596851269290451 := rfl
  have hBridge23 : ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH4) = N3.frac (2566140616323354013218534441671066008134900) (1024097311588071681975552106944736005002187429611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1024097311588071681975552106944736005002187429611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7168681181116501773828864748613152035015312007277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1024097311588071681975552106944736005002187429611 + (2566140616323354013218534441671066008134900 : Int) * 7) * (7168681181116501773828864748613152035015312007277 : Int) = (1024115274572385945453644636685827702464244373911 : Int) * 7 * 1024097311588071681975552106944736005002187429611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH4)) = N3.frac (1024115274572385945453644636685827702464244373911) (7168681181116501773828864748613152035015312007277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7168681181116501773828864748613152035015312007277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7168681181116501773828864748613152035015312007277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1024115274572385945453644636685827702464244373911 : Int) * 7168681181116501773828864748613152035015312007277 = (1024115274572385945453644636685827702464244373911 : Int) * 7168681181116501773828864748613152035015312007277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH4)) = q11EdgeS004G013082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 3 2 q11EdgeS004G013082F03LogH4 q11EdgeS004G013082F03LogH3 q11EdgeS004G013082F03LogH4_exact hBridge32
theorem q11EdgeS004G013082F03LogH2_exact : hsum (q11EdgeS004G013082F03LogY ^ 2) 2 4 = q11EdgeS004G013082F03LogH2 := by
  have hBridge1 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt2 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge6 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge8 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogH2 = N3.frac (312480191607474987072612284798862357593193304924151882099325784638498464) (1562375790611184018338712988406196673246774777684773400062983023609946695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F03LogH3 = N3.frac (1024115274572385945453644636685827702464244373911) (7168681181116501773828864748613152035015312007277) := rfl
  have hInt19 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7168681181116501773828864748613152035015312007277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (312475158122236803667742597681239334649354955536954680012596604721989339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6880943491834115025 : Int) * (1024115274572385945453644636685827702464244373911 : Int) * (312475158122236803667742597681239334649354955536954680012596604721989339 : Int) = (1006697047636680973937423524604588767669877439440417345835983301825 : Int) * 305122525551483346154449 * 7168681181116501773828864748613152035015312007277 := rfl
  have hBridge23 : ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH3) = N3.frac (1006697047636680973937423524604588767669877439440417345835983301825) (312475158122236803667742597681239334649354955536954680012596604721989339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312475158122236803667742597681239334649354955536954680012596604721989339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1562375790611184018338712988406196673246774777684773400062983023609946695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 312475158122236803667742597681239334649354955536954680012596604721989339 + (1006697047636680973937423524604588767669877439440417345835983301825 : Int) * 5) * (1562375790611184018338712988406196673246774777684773400062983023609946695 : Int) = (312480191607474987072612284798862357593193304924151882099325784638498464 : Int) * 5 * 312475158122236803667742597681239334649354955536954680012596604721989339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH3)) = N3.frac (312480191607474987072612284798862357593193304924151882099325784638498464) (1562375790611184018338712988406196673246774777684773400062983023609946695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1562375790611184018338712988406196673246774777684773400062983023609946695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1562375790611184018338712988406196673246774777684773400062983023609946695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312480191607474987072612284798862357593193304924151882099325784638498464 : Int) * 1562375790611184018338712988406196673246774777684773400062983023609946695 = (312480191607474987072612284798862357593193304924151882099325784638498464 : Int) * 1562375790611184018338712988406196673246774777684773400062983023609946695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH3)) = q11EdgeS004G013082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 2 3 q11EdgeS004G013082F03LogH3 q11EdgeS004G013082F03LogH2 q11EdgeS004G013082F03LogH3_exact hBridge32
theorem q11EdgeS004G013082F03LogH1_exact : hsum (q11EdgeS004G013082F03LogY ^ 2) 1 5 = q11EdgeS004G013082F03LogH1 := by
  have hBridge1 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt2 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge6 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge8 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogH1 = N3.frac (95344499513480459093779834007072692433305921488063763210378840988679643924332515160906582512171) (286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F03LogH2 = N3.frac (312480191607474987072612284798862357593193304924151882099325784638498464) (1562375790611184018338712988406196673246774777684773400062983023609946695) := rfl
  have hInt19 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1562375790611184018338712988406196673246774777684773400062983023609946695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95343209418355997974422587642412003043192059823208084394469724950633521232348588450754825419211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6880943491834115025 : Int) * (312480191607474987072612284798862357593193304924151882099325784638498464 : Int) * (95343209418355997974422587642412003043192059823208084394469724950633521232348588450754825419211 : Int) = (430031708153706452415454886896463371287221618559605303038679348707563994642236717252364320 : Int) * 305122525551483346154449 * 1562375790611184018338712988406196673246774777684773400062983023609946695 := rfl
  have hBridge23 : ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH2) = N3.frac (430031708153706452415454886896463371287221618559605303038679348707563994642236717252364320) (95343209418355997974422587642412003043192059823208084394469724950633521232348588450754825419211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95343209418355997974422587642412003043192059823208084394469724950633521232348588450754825419211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95343209418355997974422587642412003043192059823208084394469724950633521232348588450754825419211 + (430031708153706452415454886896463371287221618559605303038679348707563994642236717252364320 : Int) * 3) * (286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633 : Int) = (95344499513480459093779834007072692433305921488063763210378840988679643924332515160906582512171 : Int) * 3 * 95343209418355997974422587642412003043192059823208084394469724950633521232348588450754825419211 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH2)) = N3.frac (95344499513480459093779834007072692433305921488063763210378840988679643924332515160906582512171) (286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95344499513480459093779834007072692433305921488063763210378840988679643924332515160906582512171 : Int) * 286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633 = (95344499513480459093779834007072692433305921488063763210378840988679643924332515160906582512171 : Int) * 286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH2)) = q11EdgeS004G013082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 1 4 q11EdgeS004G013082F03LogH2 q11EdgeS004G013082F03LogH1 q11EdgeS004G013082F03LogH2_exact hBridge32
theorem q11EdgeS004G013082F03LogH0_exact : hsum (q11EdgeS004G013082F03LogY ^ 2) 0 6 = q11EdgeS004G013082F03LogH0 := by
  have hBridge1 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt2 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge6 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge8 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F03LogH0 = N3.frac (29091579538617225435427165737162128056658512576353302398695028492037545918981078671845731884084940956552574912869876164) (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F03LogH1 = N3.frac (95344499513480459093779834007072692433305921488063763210378840988679643924332515160906582512171) (286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633) := rfl
  have hInt19 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6880943491834115025 : Int) * (95344499513480459093779834007072692433305921488063763210378840988679643924332515160906582512171 : Int) * (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 : Int) = (218686704469821437117445116124015644850035540366957888396695297532332809252025687541678226862643314607921692156425 : Int) * 305122525551483346154449 * 286029628255067993923267762927236009129576179469624253183409174851900563697045765352264476257633 := rfl
  have hBridge23 : ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH1) = N3.frac (218686704469821437117445116124015644850035540366957888396695297532332809252025687541678226862643314607921692156425) (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 + (218686704469821437117445116124015644850035540366957888396695297532332809252025687541678226862643314607921692156425 : Int) * 1) * (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 : Int) = (29091579538617225435427165737162128056658512576353302398695028492037545918981078671845731884084940956552574912869876164 : Int) * 1 * 29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH1)) = N3.frac (29091579538617225435427165737162128056658512576353302398695028492037545918981078671845731884084940956552574912869876164) (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29091579538617225435427165737162128056658512576353302398695028492037545918981078671845731884084940956552574912869876164 : Int) * 29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 = (29091579538617225435427165737162128056658512576353302398695028492037545918981078671845731884084940956552574912869876164 : Int) * 29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F03LogY ^ 2) * q11EdgeS004G013082F03LogH1)) = q11EdgeS004G013082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 0 5 q11EdgeS004G013082F03LogH1 q11EdgeS004G013082F03LogH0 q11EdgeS004G013082F03LogH1_exact hBridge32
theorem q11EdgeS004G013082F03LogP0_exact : (q11EdgeS004G013082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F03LogP0 := by
  have hBridge1 : q11EdgeS004G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082F03LogP1_exact : (q11EdgeS004G013082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F03LogP1 := by
  have hBridge1 : q11EdgeS004G013082F03LogP1 = N3.frac (6880943491834115025) (305122525551483346154449) := rfl
  have hBridge2 : q11EdgeS004G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt4 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge8 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge10 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6880943491834115025 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 1 * 305122525551483346154449 := rfl
  have hBridge15 : (q11EdgeS004G013082F03LogP0 * (q11EdgeS004G013082F03LogY ^ 2)) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6880943491834115025 : Int) * 305122525551483346154449 = (6880943491834115025 : Int) * 305122525551483346154449 := rfl
  have hBridge19 : (q11EdgeS004G013082F03LogP0 * (q11EdgeS004G013082F03LogY ^ 2)) = q11EdgeS004G013082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 0 q11EdgeS004G013082F03LogP0 q11EdgeS004G013082F03LogP1 q11EdgeS004G013082F03LogP0_exact hBridge19
theorem q11EdgeS004G013082F03LogP2_exact : (q11EdgeS004G013082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F03LogP2 := by
  have hBridge1 : q11EdgeS004G013082F03LogP2 = N3.frac (47347383337814263785733852424930750625) (93099755598915607452322918813157818636562493601) := rfl
  have hBridge2 : q11EdgeS004G013082F03LogP1 = N3.frac (6880943491834115025) (305122525551483346154449) := rfl
  have hBridge3 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt4 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge8 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge10 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge9.trans hBridge8
  have hInt11 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93099755598915607452322918813157818636562493601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6880943491834115025 : Int) * (6880943491834115025 : Int) * (93099755598915607452322918813157818636562493601 : Int) = (47347383337814263785733852424930750625 : Int) * 305122525551483346154449 * 305122525551483346154449 := rfl
  have hBridge15 : (q11EdgeS004G013082F03LogP1 * (q11EdgeS004G013082F03LogY ^ 2)) = N3.frac (47347383337814263785733852424930750625) (93099755598915607452322918813157818636562493601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93099755598915607452322918813157818636562493601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93099755598915607452322918813157818636562493601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47347383337814263785733852424930750625 : Int) * 93099755598915607452322918813157818636562493601 = (47347383337814263785733852424930750625 : Int) * 93099755598915607452322918813157818636562493601 := rfl
  have hBridge19 : (q11EdgeS004G013082F03LogP1 * (q11EdgeS004G013082F03LogY ^ 2)) = q11EdgeS004G013082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 1 q11EdgeS004G013082F03LogP1 q11EdgeS004G013082F03LogP2 q11EdgeS004G013082F03LogP1_exact hBridge19
theorem q11EdgeS004G013082F03LogP3_exact : (q11EdgeS004G013082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F03LogP3 := by
  have hBridge1 : q11EdgeS004G013082F03LogP3 = N3.frac (325794669233708076399907898584675801597605355555840640625) (28406832556566982151612963425567212240850450503359516364781509520180849) := rfl
  have hBridge2 : q11EdgeS004G013082F03LogP2 = N3.frac (47347383337814263785733852424930750625) (93099755598915607452322918813157818636562493601) := rfl
  have hBridge3 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt4 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge8 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge10 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge9.trans hBridge8
  have hInt11 : (93099755598915607452322918813157818636562493601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28406832556566982151612963425567212240850450503359516364781509520180849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47347383337814263785733852424930750625 : Int) * (6880943491834115025 : Int) * (28406832556566982151612963425567212240850450503359516364781509520180849 : Int) = (325794669233708076399907898584675801597605355555840640625 : Int) * 93099755598915607452322918813157818636562493601 * 305122525551483346154449 := rfl
  have hBridge15 : (q11EdgeS004G013082F03LogP2 * (q11EdgeS004G013082F03LogY ^ 2)) = N3.frac (325794669233708076399907898584675801597605355555840640625) (28406832556566982151612963425567212240850450503359516364781509520180849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28406832556566982151612963425567212240850450503359516364781509520180849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28406832556566982151612963425567212240850450503359516364781509520180849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325794669233708076399907898584675801597605355555840640625 : Int) * 28406832556566982151612963425567212240850450503359516364781509520180849 = (325794669233708076399907898584675801597605355555840640625 : Int) * 28406832556566982151612963425567212240850450503359516364781509520180849 := rfl
  have hBridge19 : (q11EdgeS004G013082F03LogP2 * (q11EdgeS004G013082F03LogY ^ 2)) = q11EdgeS004G013082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 2 q11EdgeS004G013082F03LogP2 q11EdgeS004G013082F03LogP3 q11EdgeS004G013082F03LogP2_exact hBridge19
theorem q11EdgeS004G013082F03LogP4_exact : (q11EdgeS004G013082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F03LogP4 := by
  have hBridge1 : q11EdgeS004G013082F03LogP4 = N3.frac (2241774708937931774770818110754724156173904293365183974231457826725937890625) (8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201) := rfl
  have hBridge2 : q11EdgeS004G013082F03LogP3 = N3.frac (325794669233708076399907898584675801597605355555840640625) (28406832556566982151612963425567212240850450503359516364781509520180849) := rfl
  have hBridge3 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt4 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge8 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge10 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge9.trans hBridge8
  have hInt11 : (28406832556566982151612963425567212240850450503359516364781509520180849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325794669233708076399907898584675801597605355555840640625 : Int) * (6880943491834115025 : Int) * (8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201 : Int) = (2241774708937931774770818110754724156173904293365183974231457826725937890625 : Int) * 28406832556566982151612963425567212240850450503359516364781509520180849 * 305122525551483346154449 := rfl
  have hBridge15 : (q11EdgeS004G013082F03LogP3 * (q11EdgeS004G013082F03LogY ^ 2)) = N3.frac (2241774708937931774770818110754724156173904293365183974231457826725937890625) (8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2241774708937931774770818110754724156173904293365183974231457826725937890625 : Int) * 8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201 = (2241774708937931774770818110754724156173904293365183974231457826725937890625 : Int) * 8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201 := rfl
  have hBridge19 : (q11EdgeS004G013082F03LogP3 * (q11EdgeS004G013082F03LogY ^ 2)) = q11EdgeS004G013082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 3 q11EdgeS004G013082F03LogP3 q11EdgeS004G013082F03LogP4 q11EdgeS004G013082F03LogP3_exact hBridge19
theorem q11EdgeS004G013082F03LogP5_exact : (q11EdgeS004G013082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F03LogP5 := by
  have hBridge1 : q11EdgeS004G013082F03LogP5 = N3.frac (15425525093624779136001469581703891597647923719883217237513369225046519970292315023662119140625) (2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249) := rfl
  have hBridge2 : q11EdgeS004G013082F03LogP4 = N3.frac (2241774708937931774770818110754724156173904293365183974231457826725937890625) (8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201) := rfl
  have hBridge3 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt4 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge8 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge10 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge9.trans hBridge8
  have hInt11 : (8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2241774708937931774770818110754724156173904293365183974231457826725937890625 : Int) * (6880943491834115025 : Int) * (2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249 : Int) = (15425525093624779136001469581703891597647923719883217237513369225046519970292315023662119140625 : Int) * 8667564492577817997674780694764727549381096347564371308588156813693956475668053495523165947201 * 305122525551483346154449 := rfl
  have hBridge15 : (q11EdgeS004G013082F03LogP4 * (q11EdgeS004G013082F03LogY ^ 2)) = N3.frac (15425525093624779136001469581703891597647923719883217237513369225046519970292315023662119140625) (2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15425525093624779136001469581703891597647923719883217237513369225046519970292315023662119140625 : Int) * 2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249 = (15425525093624779136001469581703891597647923719883217237513369225046519970292315023662119140625 : Int) * 2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249 := rfl
  have hBridge19 : (q11EdgeS004G013082F03LogP4 * (q11EdgeS004G013082F03LogY ^ 2)) = q11EdgeS004G013082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 4 q11EdgeS004G013082F03LogP4 q11EdgeS004G013082F03LogP5 q11EdgeS004G013082F03LogP4_exact hBridge19
theorem q11EdgeS004G013082F03LogP6_exact : (q11EdgeS004G013082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F03LogP6 := by
  have hBridge1 : q11EdgeS004G013082F03LogP6 = N3.frac (106142166501101251841288875874305229778384752712564318765415101737712460670768327060572743287219911520410400390625) (806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801) := rfl
  have hBridge2 : q11EdgeS004G013082F03LogP5 = N3.frac (15425525093624779136001469581703891597647923719883217237513369225046519970292315023662119140625) (2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249) := rfl
  have hBridge3 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hInt4 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge8 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge10 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge9.trans hBridge8
  have hInt11 : (2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15425525093624779136001469581703891597647923719883217237513369225046519970292315023662119140625 : Int) * (6880943491834115025 : Int) * (806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801 : Int) = (106142166501101251841288875874305229778384752712564318765415101737712460670768327060572743287219911520410400390625 : Int) * 2644669168355705055817277117458727640092151140073903221891511981521819416924711513287108200532552573930724271925247249 * 305122525551483346154449 := rfl
  have hBridge15 : (q11EdgeS004G013082F03LogP5 * (q11EdgeS004G013082F03LogY ^ 2)) = N3.frac (106142166501101251841288875874305229778384752712564318765415101737712460670768327060572743287219911520410400390625) (806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106142166501101251841288875874305229778384752712564318765415101737712460670768327060572743287219911520410400390625 : Int) * 806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801 = (106142166501101251841288875874305229778384752712564318765415101737712460670768327060572743287219911520410400390625 : Int) * 806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801 := rfl
  have hBridge19 : (q11EdgeS004G013082F03LogP5 * (q11EdgeS004G013082F03LogY ^ 2)) = q11EdgeS004G013082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03LogY ^ 2) 5 q11EdgeS004G013082F03LogP5 q11EdgeS004G013082F03LogP6 q11EdgeS004G013082F03LogP5_exact hBridge19
def q11EdgeS004G013082F03LogPositive : QI := ⟨((3821059795749 : Rat) / 1099511627776), ((3821059795751 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082F03LogPositive_exact : logPos q11EdgeS004G013082F03LogArgument q11EdgeS004G013082F03LogK = q11EdgeS004G013082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082F03LogArgument q11EdgeS004G013082F03LogK q11EdgeS004G013082F03LogDown q11EdgeS004G013082F03LogUp q11EdgeS004G013082F03LogY q11EdgeS004G013082F03LogH0 q11EdgeS004G013082F03LogP6 q11EdgeS004G013082F03LogPositive
    q11EdgeS004G013082F03LogDown_exact q11EdgeS004G013082F03LogUp_exact q11EdgeS004G013082F03LogY_exact q11EdgeS004G013082F03LogH0_exact q11EdgeS004G013082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F03LogDown = N3.frac (277501062199) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G013082F03LogUp = N3.frac (1110004248797) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082F03LogY = N3.frac (2623155255) (552378969143) := rfl
  have hBridge7 : q11EdgeS004G013082F03LogH0 = N3.frac (29091579538617225435427165737162128056658512576353302398695028492037545918981078671845731884084940956552574912869876164) (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739) := rfl
  have hBridge8 : q11EdgeS004G013082F03LogP6 = N3.frac (106142166501101251841288875874305229778384752712564318765415101737712460670768327060572743287219911520410400390625) (806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (277501062199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277501062198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (552378969143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552378969142 rfl
  have hInt15 : (0 : Int) * 552378969143 ≤ (2623155255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2623155255 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G013082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2623155255 : Int) * (29091579538617225435427165737162128056658512576353302398695028492037545918981078671845731884084940956552574912869876164 : Int) * (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 : Int) = (76311729742974250334460432973192784998806715005144753923740969131263014234679020763620552141058463736545613566475782790795841820 : Int) * 552378969143 * 29091360851912755613990048292046004041013662540812935440806631796740013586171826646158190205858078313237966991177719739 := rfl
  have hBridge21 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0) = N3.frac (76311729742974250334460432973192784998806715005144753923740969131263014234679020763620552141058463736545613566475782790795841820) (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (76311729742974250334460432973192784998806715005144753923740969131263014234679020763620552141058463736545613566475782790795841820 : Int) * (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 : Int) = (152623459485948500668920865946385569997613430010289507847481938262526028469358041527241104282116927473091227132951565581591683640 : Int) * 1 * 16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) = N3.frac (152623459485948500668920865946385569997613430010289507847481938262526028469358041527241104282116927473091227132951565581591683640) (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (445741179458558543278758890723161900776530271824979036316777750495421021092569912581742805651804675160328988764685255336042998665655865119132104683763543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2623155255 : Int) * (106142166501101251841288875874305229778384752712564318765415101737712460670768327060572743287219911520410400390625 : Int) * (445741179458558543278758890723161900776530271824979036316777750495421021092569912581742805651804675160328988764685255336042998665655865119132104683763543 : Int) = (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375 : Int) * 552378969143 * 806948135896833827222541583458327600343505157916064322019436899391876638372760989918205926651601443662403414784898458039959372830397666360801 := rfl
  have hBridge31 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) = N3.frac (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375) (445741179458558543278758890723161900776530271824979036316777750495421021092569912581742805651804675160328988764685255336042998665655865119132104683763543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (552378969143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2623155255 : Int) * (2623155255 : Int) * (305122525551483346154449 : Int) = (6880943491834115025 : Int) * 552378969143 * 552378969143 := rfl
  have hBridge36 : (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) = N3.frac (6880943491834115025) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G013082F03LogY ^ 2) = (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogY) := pow_two q11EdgeS004G013082F03LogY
  have hBridge38 : (q11EdgeS004G013082F03LogY ^ 2) = N3.frac (6880943491834115025) (305122525551483346154449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 305122525551483346154449 - (6880943491834115025 : Int) * 1) * (305122525551483346154449 : Int) = (305115644607991512039424 : Int) * 1 * 305122525551483346154449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2)) = N3.frac (305115644607991512039424) (305122525551483346154449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (445741179458558543278758890723161900776530271824979036316777750495421021092569912581742805651804675160328988764685255336042998665655865119132104683763543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (305122525551483346154449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (445731127366002301260609318036467161508990505193430977588236716267402012802871269107853806828571619055796826274380973701069460938135836502334439705018368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (305115644607991512039424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375 : Int) * 305122525551483346154449 * (445731127366002301260609318036467161508990505193430977588236716267402012802871269107853806828571619055796826274380973701069460938135836502334439705018368 : Int) = (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375 : Int) * 445741179458558543278758890723161900776530271824979036316777750495421021092569912581742805651804675160328988764685255336042998665655865119132104683763543 * (305115644607991512039424 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))) = N3.frac (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375) (445731127366002301260609318036467161508990505193430977588236716267402012802871269107853806828571619055796826274380973701069460938135836502334439705018368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (445731127366002301260609318036467161508990505193430977588236716267402012802871269107853806828571619055796826274380973701069460938135836502334439705018368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375 : Int) * (222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184 : Int) = (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375 : Int) * 1 * 445731127366002301260609318036467161508990505193430977588236716267402012802871269107853806828571619055796826274380973701069460938135836502334439705018368 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2)))) = N3.frac (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375) (222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G013082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G013082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G013082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G013082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1110004248797 : Int) * 274877906944 - (277501062199 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G013082F03LogUp - q11EdgeS004G013082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1110004248796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (277501062199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1110004248796 : Int) = (1 : Int) * 1099511627776 * (277501062199 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G013082F03LogUp - q11EdgeS004G013082F03LogDown) / q11EdgeS004G013082F03LogDown) = N3.frac (1) (1110004248796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((152623459485948500668920865946385569997613430010289507847481938262526028469358041527241104282116927473091227132951565581591683640 : Int) * 222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184 - (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375 : Int) * 16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677) * (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) = (23283902611678426818990909867373971323617419176169661366237764022356789474358522444587459179919631007966136131717520356716682771336321495244424871583555 : Int) * 16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 * 222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) = N3.frac (23283902611678426818990909867373971323617419176169661366237764022356789474358522444587459179919631007966136131717520356716682771336321495244424871583555) (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G013082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23283902611678426818990909867373971323617419176169661366237764022356789474358522444587459179919631007966136131717520356716682771336321495244424871583555 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024) * (233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 : Int) = (812493223543578509800459012807707479352553847850779456906814287469508376957038335080199388636382110798127490253416478158804196721751094357711381900648036389180393946579 : Int) * 2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) + ((q11EdgeS004G013082F03LogK : Rat) * L2.lo)) = N3.frac (812493223543578509800459012807707479352553847850779456906814287469508376957038335080199388636382110798127490253416478158804196721751094357711381900648036389180393946579) (233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((152623459485948500668920865946385569997613430010289507847481938262526028469358041527241104282116927473091227132951565581591683640 : Int) * 222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184 + (278427381834448712054555340722726482967152449489838597294993736379640072887506762016500094863636885245399581541322021484375 : Int) * 16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677) * (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) = (23283902611678426818990909873499373723975290841369878862137746647634143363134971585077321380271712611491284896080522443716694246735112289153509344239805 : Int) * 16069455918346594225828308904621159518507539207073123443992577568281214612709408202474160127218404258425352457035810204938183013677 * 222865563683001150630304659018233580754495252596715488794118358133701006401435634553926903414285809527898413137190486850534730469067918251167219852509184 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) = N3.frac (23283902611678426818990909873499373723975290841369878862137746647634143363134971585077321380271712611491284896080522443716694246735112289153509344239805) (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1110004248796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((23283902611678426818990909873499373723975290841369878862137746647634143363134971585077321380271712611491284896080522443716694246735112289153509344239805 : Int) * 1110004248796 + (1 : Int) * 2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024) * (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) = (23283902613886996023272902468472654532177961670220726466099885433954751629455324343245136234068213860498332759736331124044439844529434009006483286876349 : Int) * 2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 * 1110004248796 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) + ((q11EdgeS004G013082F03LogUp - q11EdgeS004G013082F03LogDown) / q11EdgeS004G013082F03LogDown)) = N3.frac (23283902613886996023272902468472654532177961670220726466099885433954751629455324343245136234068213860498332759736331124044439844529434009006483286876349) (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G013082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((23283902613886996023272902468472654532177961670220726466099885433954751629455324343245136234068213860498332759736331124044439844529434009006483286876349 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024) * (233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 : Int) = (812493223543789135374240941690655758398920281827911673555045732811039874343853722004562642459302675712163113452479257613165365563660368391309468123400753359987869712941 : Int) * 2451521200513012656933351249200569388299447778563870376735301939470711070415791980093195937557143904806882544509095355355882035159747100762839418377601024 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) + ((q11EdgeS004G013082F03LogUp - q11EdgeS004G013082F03LogDown) / q11EdgeS004G013082F03LogDown)) + ((q11EdgeS004G013082F03LogK : Rat) * L2.hi)) = N3.frac (812493223543789135374240941690655758398920281827911673555045732811039874343853722004562642459302675712163113452479257613165365563660368391309468123400753359987869712941) (233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3821059795749 : Int) * 233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 ≤ (812493223543578509800459012807707479352553847850779456906814287469508376957038335080199388636382110798127490253416478158804196721751094357711381900648036389180393946579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67004296585344819995993216036703035270812269980123326946864945695405419796257983549312667265264972609664019676046865338655886180185744248499396748216382708013076578304 rfl
  have hInt114 : (812493223543578509800459012807707479352553847850779456906814287469508376957038335080199388636382110798127490253416478158804196721751094357711381900648036389180393946579 : Int) * 1099511627776 < ((3821059795749 : Int)+1) * 233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166790983920122848244873564168124215047662287759503593441862427377286599705980478907695307126399904786622233729437844911805886276912940135163725274183617291986923421695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) + ((q11EdgeS004G013082F03LogK : Rat) * L2.lo))) = N3.frac (3821059795749) 1099511627776 := root129_rdn_cert (3821059795749 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3821059795751 : Int)-1) * 233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 < (812493223543789135374240941690655758398920281827911673555045732811039874343853722004562642459302675712163113452479257613165365563660368391309468123400753359987869712941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64794283560099766298658100120106585317414799508539665614606521174789798303926924251549879850381668065482881750100010661832814114968156802075438824963935690368762249215 rfl
  have hInt118 : (812493223543789135374240941690655758398920281827911673555045732811039874343853722004562642459302675712163113452479257613165365563660368391309468123400753359987869712941 : Int) * 1099511627776 ≤ (3821059795751 : Int) * 233795280505467668240866780204827250318474557739626920388727373072692019502238462457007974391664877396286253405484710250461772457098684383663122022400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169000996945367901942208680084720665001059758231087254774120851897902221198311538205458094541283209330803371655384699588628958342130527581587683197436064309631237750784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) + ((q11EdgeS004G013082F03LogUp - q11EdgeS004G013082F03LogDown) / q11EdgeS004G013082F03LogDown)) + ((q11EdgeS004G013082F03LogK : Rat) * L2.hi))) = N3.frac (3821059795751) 1099511627776 := root129_rup_cert (3821059795751 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G013082F03LogPositive.lo = N3.frac (3821059795749) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G013082F03LogPositive.hi = N3.frac (3821059795751) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3821059795749 : Int) * 1099511627776 = (3821059795749 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) + ((q11EdgeS004G013082F03LogK : Rat) * L2.lo))) = q11EdgeS004G013082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3821059795751 : Int) * 1099511627776 = (3821059795751 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082F03LogY * q11EdgeS004G013082F03LogP6) / ((1 : Rat) - (q11EdgeS004G013082F03LogY ^ 2))))) + ((q11EdgeS004G013082F03LogUp - q11EdgeS004G013082F03LogDown) / q11EdgeS004G013082F03LogDown)) + ((q11EdgeS004G013082F03LogK : Rat) * L2.hi))) = q11EdgeS004G013082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G013082F03LogValue : QI := ⟨((3821059795749 : Rat) / 1099511627776), ((3821059795751 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082F03LogValue_exact : logI q11EdgeS004G013082F03LogArgument = q11EdgeS004G013082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082F03LogArgument q11EdgeS004G013082F03LogK q11EdgeS004G013082F03LogPositive q11EdgeS004G013082F03LogValue q11EdgeS004G013082F03LogK_exact q11EdgeS004G013082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F03LogArgument = N3.frac (1005882205880293787618556773007012866309633401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (1005882205880293787618556773007012866309633401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005882205880293787618556773007012866309633400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F03LogPositive.lo = N3.frac (3821059795749) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G013082F03LogPositive.hi = N3.frac (3821059795751) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G013082F03LogValue.lo = N3.frac (3821059795749) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G013082F03LogValue.hi = N3.frac (3821059795751) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3821059795749 : Int) * 1099511627776 = (3821059795749 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G013082F03LogPositive.lo = q11EdgeS004G013082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3821059795751 : Int) * 1099511627776 = (3821059795751 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G013082F03LogPositive.hi = q11EdgeS004G013082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082F03AtanMagnitude : Rat := ((31474968674943542034549 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082F03AtanReduced : Rat := ((3899814456050000000000 : Rat) / 31474968674943542034549)
def q11EdgeS004G013082F03AtanRatio : Rat := ((3899814456050000000000 : Rat) / 31474968674943542034549)
def q11EdgeS004G013082F03AtanDown : Rat := ((136231790565 : Rat) / 1099511627776)
def q11EdgeS004G013082F03AtanUp : Rat := ((68115895283 : Rat) / 549755813888)
def q11EdgeS004G013082F03AtanIndex : Nat := 0
theorem q11EdgeS004G013082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082F03AtanArgument = q11EdgeS004G013082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082F03AtanArgument = N3.frac (31474968674943542034549) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (31474968674943542034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31474968674943542034549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082F03AtanMagnitude = N3.frac (31474968674943542034549) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31474968674943542034549 : Int) * 3899814456050000000000 = (31474968674943542034549 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082F03AtanArgument = q11EdgeS004G013082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082F03AtanMagnitude = q11EdgeS004G013082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G013082F03AtanMagnitude = N3.frac (31474968674943542034549) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (31474968674943542034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27575154218893542034548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (31474968674943542034549 : Int) = (3899814456050000000000 : Int) * 1 * (31474968674943542034549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082F03AtanMagnitude) = N3.frac (3899814456050000000000) (31474968674943542034549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082F03AtanReduced = N3.frac (3899814456050000000000) (31474968674943542034549) := rfl
  have hInt14 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 31474968674943542034549 = (3899814456050000000000 : Int) * 31474968674943542034549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082F03AtanMagnitude) = q11EdgeS004G013082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082F03AtanIndex_exact : atIdx q11EdgeS004G013082F03AtanReduced = q11EdgeS004G013082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G013082F03AtanReduced = N3.frac (3899814456050000000000) (31474968674943542034549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31474968674943542034549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31474968674943542034548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3899814456050000000000 : Int) * 8 < (1 : Int) * 31474968674943542034549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276453026543542034548 rfl
  have hBridge13 : q11EdgeS004G013082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G013082F03AtanIndex]
theorem q11EdgeS004G013082F03AtanRatio_exact : (q11EdgeS004G013082F03AtanReduced - (q11EdgeS004G013082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082F03AtanReduced * ((q11EdgeS004G013082F03AtanIndex : Rat) / 4)) = q11EdgeS004G013082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G013082F03AtanReduced = N3.frac (3899814456050000000000) (31474968674943542034549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G013082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G013082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G013082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 1 - (0 : Int) * 31474968674943542034549) * (31474968674943542034549 : Int) = (3899814456050000000000 : Int) * 31474968674943542034549 * 1 := rfl
  have hBridge16 : (q11EdgeS004G013082F03AtanReduced - ((q11EdgeS004G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3899814456050000000000) (31474968674943542034549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31474968674943542034549 * 1 := rfl
  have hBridge22 : (q11EdgeS004G013082F03AtanReduced * ((q11EdgeS004G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082F03AtanReduced * ((q11EdgeS004G013082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3899814456050000000000 : Int) * 1 * (31474968674943542034549 : Int) = (3899814456050000000000 : Int) * 31474968674943542034549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082F03AtanReduced - ((q11EdgeS004G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F03AtanReduced * ((q11EdgeS004G013082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3899814456050000000000) (31474968674943542034549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082F03AtanRatio = N3.frac (3899814456050000000000) (31474968674943542034549) := rfl
  have hInt35 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31474968674943542034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3899814456050000000000 : Int) * 31474968674943542034549 = (3899814456050000000000 : Int) * 31474968674943542034549 := rfl
  have hBridge38 : ((q11EdgeS004G013082F03AtanReduced - ((q11EdgeS004G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F03AtanReduced * ((q11EdgeS004G013082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082F03AtanDown_exact : rdn q11EdgeS004G013082F03AtanRatio = q11EdgeS004G013082F03AtanDown := by
  have hBridge1 : q11EdgeS004G013082F03AtanRatio = N3.frac (3899814456050000000000) (31474968674943542034549) := rfl
  have hInt2 : 0 < (31474968674943542034549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136231790565 : Int) * 31474968674943542034549 ≤ (3899814456050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31067329594846637769815 rfl
  have hInt4 : (3899814456050000000000 : Int) * 1099511627776 < ((136231790565 : Int)+1) * 31474968674943542034549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407639080096904264733 rfl
  have hBridge5 : (rdn q11EdgeS004G013082F03AtanRatio) = N3.frac (136231790565) 1099511627776 := root129_rdn_cert (136231790565 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136231790565 : Int) * 1099511627776 = (136231790565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082F03AtanRatio) = q11EdgeS004G013082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082F03AtanUp_exact : rup q11EdgeS004G013082F03AtanRatio = q11EdgeS004G013082F03AtanUp := by
  have hBridge1 : q11EdgeS004G013082F03AtanRatio = N3.frac (3899814456050000000000) (31474968674943542034549) := rfl
  have hInt2 : 0 < (31474968674943542034549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136231790566 : Int)-1) * 31474968674943542034549 < (3899814456050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31067329594846637769814 rfl
  have hInt4 : (3899814456050000000000 : Int) * 1099511627776 ≤ (136231790566 : Int) * 31474968674943542034549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 407639080096904264734 rfl
  have hBridge5 : (rup q11EdgeS004G013082F03AtanRatio) = N3.frac (136231790566) 1099511627776 := root129_rup_cert (136231790566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F03AtanUp = N3.frac (68115895283) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136231790566 : Int) * 549755813888 = (68115895283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082F03AtanRatio) = q11EdgeS004G013082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082F03AtanH0 : Rat := ((197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G013082F03AtanH1 : Rat := ((162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G013082F03AtanH2 : Rat := ((134572984443380342723542354425642901383951505204732191326874868587841327877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G013082F03AtanH3 : Rat := ((15886971718902154320218986946654306446966448956311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G013082F03AtanH4 : Rat := ((13131152108916006714594911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G013082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F03AtanP1 : Rat := ((18559100760546023019225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G013082F03AtanP2 : Rat := ((344440221040099970062450525359523584719600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G013082F03AtanP3 : Rat := ((6392500768267959634296844548111664782066458842670166408298697015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G013082F03AtanP4 : Rat := ((118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G013082F03AtanP5 : Rat := ((2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G013082F03AtanP6 : Rat := ((40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G013082F03AtanH6_exact : hsum (-q11EdgeS004G013082F03AtanDown ^ 2) 6 0 = q11EdgeS004G013082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge8 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (-18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082F03AtanH5_exact : hsum (-q11EdgeS004G013082F03AtanDown ^ 2) 5 1 = q11EdgeS004G013082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge8 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (-18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18559100760546023019225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH6)) = q11EdgeS004G013082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F03AtanDown ^ 2) 5 0 q11EdgeS004G013082F03AtanH6 q11EdgeS004G013082F03AtanH5 q11EdgeS004G013082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_04ec205250ce3cd7 : q11EdgeS004G013082F03AtanH4 = N3.frac (13131152108916006714594911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanH4_exact : hsum (-q11EdgeS004G013082F03AtanDown ^ 2) 4 2 = q11EdgeS004G013082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge8 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (-18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F03AtanH4 = N3.frac (13131152108916006714594911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04ec205250ce3cd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18559100760546023019225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18559100760546023019225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH5) = N3.frac (-18559100760546023019225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18559100760546023019225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13131152108916006714594911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH5)) = N3.frac (13131152108916006714594911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13131152108916006714594911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13131152108916006714594911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH5)) = q11EdgeS004G013082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F03AtanDown ^ 2) 4 1 q11EdgeS004G013082F03AtanH5 q11EdgeS004G013082F03AtanH4 q11EdgeS004G013082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_afbebb014dca9c47 : q11EdgeS004G013082F03AtanH3 = N3.frac (15886971718902154320218986946654306446966448956311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanH3_exact : hsum (-q11EdgeS004G013082F03AtanDown ^ 2) 3 3 = q11EdgeS004G013082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge8 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (-18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F03AtanH3 = N3.frac (15886971718902154320218986946654306446966448956311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afbebb014dca9c47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F03AtanH4 = N3.frac (13131152108916006714594911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04ec205250ce3cd7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18559100760546023019225 : Int) * (13131152108916006714594911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-27078041676825397145935173317829538464115573775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH4) = N3.frac (-27078041676825397145935173317829538464115573775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-27078041676825397145935173317829538464115573775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15886971718902154320218986946654306446966448956311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH4)) = N3.frac (15886971718902154320218986946654306446966448956311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15886971718902154320218986946654306446966448956311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15886971718902154320218986946654306446966448956311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH4)) = q11EdgeS004G013082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F03AtanDown ^ 2) 3 2 q11EdgeS004G013082F03AtanH4 q11EdgeS004G013082F03AtanH3 q11EdgeS004G013082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8676b774b3b0897c : q11EdgeS004G013082F03AtanH2 = N3.frac (134572984443380342723542354425642901383951505204732191326874868587841327877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanH2_exact : hsum (-q11EdgeS004G013082F03AtanDown ^ 2) 2 4 = q11EdgeS004G013082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge8 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (-18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F03AtanH2 = N3.frac (134572984443380342723542354425642901383951505204732191326874868587841327877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8676b774b3b0897c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F03AtanH3 = N3.frac (15886971718902154320218986946654306446966448956311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afbebb014dca9c47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18559100760546023019225 : Int) * (15886971718902154320218986946654306446966448956311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-294847908911050130874310626312364866952950970938093689697761782338078975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH3) = N3.frac (-294847908911050130874310626312364866952950970938093689697761782338078975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-294847908911050130874310626312364866952950970938093689697761782338078975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134572984443380342723542354425642901383951505204732191326874868587841327877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH3)) = N3.frac (134572984443380342723542354425642901383951505204732191326874868587841327877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134572984443380342723542354425642901383951505204732191326874868587841327877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134572984443380342723542354425642901383951505204732191326874868587841327877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH3)) = q11EdgeS004G013082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F03AtanDown ^ 2) 2 3 q11EdgeS004G013082F03AtanH3 q11EdgeS004G013082F03AtanH2 q11EdgeS004G013082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77a6944ce12b4668 : q11EdgeS004G013082F03AtanH1 = N3.frac (162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanH1_exact : hsum (-q11EdgeS004G013082F03AtanDown ^ 2) 1 5 = q11EdgeS004G013082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge8 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (-18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F03AtanH1 = N3.frac (162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77a6944ce12b4668
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F03AtanH2 = N3.frac (134572984443380342723542354425642901383951505204732191326874868587841327877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8676b774b3b0897c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18559100760546023019225 : Int) * (134572984443380342723542354425642901383951505204732191326874868587841327877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-499510715586417648576289774142412478082830801964728659896787990979871337918309624098526539887065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH2) = N3.frac (-499510715586417648576289774142412478082830801964728659896787990979871337918309624098526539887065) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-499510715586417648576289774142412478082830801964728659896787990979871337918309624098526539887065 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH2)) = N3.frac (162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH2)) = q11EdgeS004G013082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F03AtanDown ^ 2) 1 4 q11EdgeS004G013082F03AtanH2 q11EdgeS004G013082F03AtanH1 q11EdgeS004G013082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3993435897ebcca : q11EdgeS004G013082F03AtanH0 = N3.frac (197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanH0_exact : hsum (-q11EdgeS004G013082F03AtanDown ^ 2) 0 6 = q11EdgeS004G013082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge8 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (-18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F03AtanH0 = N3.frac (197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3993435897ebcca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F03AtanH1 = N3.frac (162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77a6944ce12b4668
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18559100760546023019225 : Int) * (162972469619150823398687802052628275390159755815568077306231839829371304871354393479472501074455157 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-1008207494952281892335071962850153091790319487984421239363777108380920056217201651657884005077550582987218460449003797775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH1) = N3.frac (-1008207494952281892335071962850153091790319487984421239363777108380920056217201651657884005077550582987218460449003797775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-1008207494952281892335071962850153091790319487984421239363777108380920056217201651657884005077550582987218460449003797775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH1)) = N3.frac (197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F03AtanDown ^ 2)) * q11EdgeS004G013082F03AtanH1)) = q11EdgeS004G013082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F03AtanDown ^ 2) 0 5 q11EdgeS004G013082F03AtanH1 q11EdgeS004G013082F03AtanH0 q11EdgeS004G013082F03AtanH1_exact hBridge33
theorem q11EdgeS004G013082F03AtanP0_exact : (q11EdgeS004G013082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7390ec98edd9df54 : q11EdgeS004G013082F03AtanP1 = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanP1_exact : (q11EdgeS004G013082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G013082F03AtanP1 = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7390ec98edd9df54
  have hBridge2 : q11EdgeS004G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge10 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18559100760546023019225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F03AtanP0 * (q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18559100760546023019225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18559100760546023019225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F03AtanP0 * (q11EdgeS004G013082F03AtanDown ^ 2)) = q11EdgeS004G013082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03AtanDown ^ 2) 0 q11EdgeS004G013082F03AtanP0 q11EdgeS004G013082F03AtanP1 q11EdgeS004G013082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0fa13004efd38f1f : q11EdgeS004G013082F03AtanP2 = N3.frac (344440221040099970062450525359523584719600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanP2_exact : (q11EdgeS004G013082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G013082F03AtanP2 = N3.frac (344440221040099970062450525359523584719600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fa13004efd38f1f
  have hBridge2 : q11EdgeS004G013082F03AtanP1 = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7390ec98edd9df54
  have hBridge3 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge10 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18559100760546023019225 : Int) * (18559100760546023019225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (344440221040099970062450525359523584719600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F03AtanP1 * (q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (344440221040099970062450525359523584719600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (344440221040099970062450525359523584719600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (344440221040099970062450525359523584719600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F03AtanP1 * (q11EdgeS004G013082F03AtanDown ^ 2)) = q11EdgeS004G013082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03AtanDown ^ 2) 1 q11EdgeS004G013082F03AtanP1 q11EdgeS004G013082F03AtanP2 q11EdgeS004G013082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_708fc9f439ba4528 : q11EdgeS004G013082F03AtanP3 = N3.frac (6392500768267959634296844548111664782066458842670166408298697015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanP3_exact : (q11EdgeS004G013082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G013082F03AtanP3 = N3.frac (6392500768267959634296844548111664782066458842670166408298697015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_708fc9f439ba4528
  have hBridge2 : q11EdgeS004G013082F03AtanP2 = N3.frac (344440221040099970062450525359523584719600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fa13004efd38f1f
  have hBridge3 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge10 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (344440221040099970062450525359523584719600625 : Int) * (18559100760546023019225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6392500768267959634296844548111664782066458842670166408298697015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F03AtanP2 * (q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (6392500768267959634296844548111664782066458842670166408298697015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6392500768267959634296844548111664782066458842670166408298697015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6392500768267959634296844548111664782066458842670166408298697015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F03AtanP2 * (q11EdgeS004G013082F03AtanDown ^ 2)) = q11EdgeS004G013082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03AtanDown ^ 2) 2 q11EdgeS004G013082F03AtanP2 q11EdgeS004G013082F03AtanP3 q11EdgeS004G013082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b4febeed2e5ffb3 : q11EdgeS004G013082F03AtanP4 = N3.frac (118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanP4_exact : (q11EdgeS004G013082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G013082F03AtanP4 = N3.frac (118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b4febeed2e5ffb3
  have hBridge2 : q11EdgeS004G013082F03AtanP3 = N3.frac (6392500768267959634296844548111664782066458842670166408298697015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_708fc9f439ba4528
  have hBridge3 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge10 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6392500768267959634296844548111664782066458842670166408298697015625 : Int) * (18559100760546023019225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F03AtanP3 * (q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F03AtanP3 * (q11EdgeS004G013082F03AtanDown ^ 2)) = q11EdgeS004G013082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03AtanDown ^ 2) 3 q11EdgeS004G013082F03AtanP3 q11EdgeS004G013082F03AtanP4 q11EdgeS004G013082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e0ecadc8a5cd15f : q11EdgeS004G013082F03AtanP5 = N3.frac (2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanP5_exact : (q11EdgeS004G013082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G013082F03AtanP5 = N3.frac (2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e0ecadc8a5cd15f
  have hBridge2 : q11EdgeS004G013082F03AtanP4 = N3.frac (118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b4febeed2e5ffb3
  have hBridge3 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge10 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118639065870152926102415693111810244341765262654253635309461781612788098015105059500390625 : Int) * (18559100760546023019225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F03AtanP4 * (q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F03AtanP4 * (q11EdgeS004G013082F03AtanDown ^ 2)) = q11EdgeS004G013082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03AtanDown ^ 2) 4 q11EdgeS004G013082F03AtanP4 q11EdgeS004G013082F03AtanP5 q11EdgeS004G013082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_639dda96e1e1571a : q11EdgeS004G013082F03AtanP6 = N3.frac (40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanP6_exact : (q11EdgeS004G013082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G013082F03AtanP6 = N3.frac (40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_639dda96e1e1571a
  have hBridge2 : q11EdgeS004G013082F03AtanP5 = N3.frac (2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e0ecadc8a5cd15f
  have hBridge3 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136231790565 : Int) * (136231790565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18559100760546023019225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F03AtanDown ^ 2) = (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanDown) := pow_two q11EdgeS004G013082F03AtanDown
  have hBridge10 : (q11EdgeS004G013082F03AtanDown ^ 2) = N3.frac (18559100760546023019225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2201834377621224893088021480390233599057973050988933901785295693561454004797052948401897762978351559129384765625 : Int) * (18559100760546023019225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F03AtanP5 * (q11EdgeS004G013082F03AtanDown ^ 2)) = N3.frac (40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F03AtanP5 * (q11EdgeS004G013082F03AtanDown ^ 2)) = q11EdgeS004G013082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F03AtanDown ^ 2) 5 q11EdgeS004G013082F03AtanP5 q11EdgeS004G013082F03AtanP6 q11EdgeS004G013082F03AtanP5_exact hBridge19
def q11EdgeS004G013082F03AtanSeries : QI := ⟨((32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Rat) / (77 * 2 ^ 520)), ((32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS004G013082F03AtanShifted : QI := ⟨((32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Rat) / (77 * 2 ^ 520)), ((32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS004G013082F03AtanPositive : QI := ⟨((36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571 : Rat) / (7343292236328125 * 2 ^ 520)), ((36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS004G013082F03AtanValue : QI := ⟨((1591567815041 : Rat) / 1099511627776), ((1591567815043 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f69b521565f122c9 : q11EdgeS004G013082F03AtanSeries.lo = N3.frac (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd9bed4ec6a0642e : q11EdgeS004G013082F03AtanSeries.hi = N3.frac (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanSeries_exact : atser q11EdgeS004G013082F03AtanRatio = q11EdgeS004G013082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082F03AtanRatio q11EdgeS004G013082F03AtanDown q11EdgeS004G013082F03AtanUp q11EdgeS004G013082F03AtanH0 q11EdgeS004G013082F03AtanP6 q11EdgeS004G013082F03AtanSeries
    q11EdgeS004G013082F03AtanDown_exact q11EdgeS004G013082F03AtanUp_exact q11EdgeS004G013082F03AtanH0_exact q11EdgeS004G013082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F03AtanDown = N3.frac (136231790565) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082F03AtanUp = N3.frac (68115895283) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082F03AtanH0 = N3.frac (197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3993435897ebcca
  have hBridge7 : q11EdgeS004G013082F03AtanP6 = N3.frac (40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_639dda96e1e1571a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (136231790565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136231790565 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (136231790565 : Int) * (197825033117739679511170704281381761231597026559865789248596993345248946839079570334824808197493062437577325781452553192177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (26950058480210101005356028963624748924913762582780378635423294317498653263568306783224040196327170040036502631851619187961179260410005 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanH0) = N3.frac (26950058480210101005356028963624748924913762582780378635423294317498653263568306783224040196327170040036502631851619187961179260410005) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (136231790565 : Int) * (40864066072306454160142958193173358807258692415628914489322909224317874899441844529226156042602416639846562688672672157143281494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5566984890796775009642368451031943829768064386941712211467732498103779338286631799302828711515821641242447961938398771150850293206605899658203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanP6) = N3.frac (5566984890796775009642368451031943829768064386941712211467732498103779338286631799302828711515821641242447961938398771150850293206605899658203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5566984890796775009642368451031943829768064386941712211467732498103779338286631799302828711515821641242447961938398771150850293206605899658203125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (428229606984367308434028342387072602289851106687824016266748653700290718329740907638679131655063203172495997072184520857757714862046607666015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanP6) / (13 : Rat)) = N3.frac (428229606984367308434028342387072602289851106687824016266748653700290718329740907638679131655063203172495997072184520857757714862046607666015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((26950058480210101005356028963624748924913762582780378635423294317498653263568306783224040196327170040036502631851619187961179260410005 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (428229606984367308434028342387072602289851106687824016266748653700290718329740907638679131655063203172495997072184520857757714862046607666015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanH0) - ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanP6) / (13 : Rat))) = N3.frac (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((26950058480210101005356028963624748924913762582780378635423294317498653263568306783224040196327170040036502631851619187961179260410005 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (428229606984367308434028342387072602289851106687824016266748653700290718329740907638679131655063203172495997072184520857757714862046607666015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (32580621536883157531685271208886584930475599112229447688460482893467628264363031815117089962527124619502217765897874577713245860312606299032878588675448894005 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanH0) + ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanP6) / (13 : Rat))) = N3.frac (32580621536883157531685271208886584930475599112229447688460482893467628264363031815117089962527124619502217765897874577713245860312606299032878588675448894005) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68115895283 : Int) * 1099511627776 - (136231790565 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G013082F03AtanUp - q11EdgeS004G013082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((32580621536883157531685271208886584930475599112229447688460482893467628264363031815117089962527124619502217765897874577713245860312606299032878588675448894005 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 520 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Int) * ((77 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanH0) + ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F03AtanUp - q11EdgeS004G013082F03AtanDown)) = N3.frac (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082F03AtanSeries.lo = N3.frac (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f69b521565f122c9
  have hBridge52 : q11EdgeS004G013082F03AtanSeries.hi = N3.frac (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd9bed4ec6a0642e
  have hInt53 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanH0) - ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanP6) / (13 : Rat))) = q11EdgeS004G013082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanH0) + ((q11EdgeS004G013082F03AtanDown * q11EdgeS004G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F03AtanUp - q11EdgeS004G013082F03AtanDown)) = q11EdgeS004G013082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a65cf94527182972 : q11EdgeS004G013082F03AtanShifted.lo = N3.frac (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5f63ef8e0f13cc6 : q11EdgeS004G013082F03AtanShifted.hi = N3.frac (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanShifted_exact : atanS q11EdgeS004G013082F03AtanReduced = q11EdgeS004G013082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082F03AtanReduced q11EdgeS004G013082F03AtanRatio q11EdgeS004G013082F03AtanIndex q11EdgeS004G013082F03AtanSeries q11EdgeS004G013082F03AtanShifted
    q11EdgeS004G013082F03AtanIndex_exact q11EdgeS004G013082F03AtanRatio_exact q11EdgeS004G013082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F03AtanSeries.lo = N3.frac (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f69b521565f122c9
  have hBridge5 : q11EdgeS004G013082F03AtanSeries.hi = N3.frac (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd9bed4ec6a0642e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt8 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt9 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G013082F03AtanSeries.lo) = N3.frac (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G013082F03AtanSeries.hi) = N3.frac (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G013082F03AtanShifted.lo = N3.frac (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a65cf94527182972
  have hBridge17 : q11EdgeS004G013082F03AtanShifted.hi = N3.frac (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5f63ef8e0f13cc6
  have hInt18 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G013082F03AtanSeries.lo) = q11EdgeS004G013082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G013082F03AtanSeries.hi) = q11EdgeS004G013082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G013082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3e9b8616c3c98e27 : q11EdgeS004G013082F03AtanPositive.lo = N3.frac (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6571b51132a50655 : q11EdgeS004G013082F03AtanPositive.hi = N3.frac (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F03AtanPositive_exact : atanP q11EdgeS004G013082F03AtanMagnitude = q11EdgeS004G013082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082F03AtanMagnitude q11EdgeS004G013082F03AtanReduced q11EdgeS004G013082F03AtanShifted q11EdgeS004G013082F03AtanPositive
    q11EdgeS004G013082F03AtanReduced_exact q11EdgeS004G013082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F03AtanMagnitude = N3.frac (31474968674943542034549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (31474968674943542034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27575154218893542034548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082F03AtanShifted.lo = N3.frac (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a65cf94527182972
  have hBridge24 : q11EdgeS004G013082F03AtanShifted.hi = N3.frac (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5f63ef8e0f13cc6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (32580621537123532170059602610702967917169672917772089745445685672083783350254185439006211915276388189438106647677181251409594170275555793160183786644033237557 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571 : Int) * 100000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F03AtanShifted.hi) = N3.frac (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (32580621536817210172209678643387744565747989931476810618030557994962548971693187044494309862750768033227338032609310194164129444100511610944123411094882487755 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797 : Int) * 200000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F03AtanShifted.lo) = N3.frac (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082F03AtanPositive.lo = N3.frac (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e9b8616c3c98e27
  have hBridge46 : q11EdgeS004G013082F03AtanPositive.hi = N3.frac (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6571b51132a50655
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F03AtanShifted.hi) = q11EdgeS004G013082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F03AtanShifted.lo) = q11EdgeS004G013082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082F03AtanValue_exact : atanI q11EdgeS004G013082F03AtanArgument = q11EdgeS004G013082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082F03AtanArgument q11EdgeS004G013082F03AtanMagnitude q11EdgeS004G013082F03AtanPositive q11EdgeS004G013082F03AtanValue
    q11EdgeS004G013082F03AtanMagnitude_exact q11EdgeS004G013082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F03AtanArgument = N3.frac (31474968674943542034549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (31474968674943542034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31474968674943542034549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F03AtanPositive.lo = N3.frac (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e9b8616c3c98e27
  have hBridge10 : q11EdgeS004G013082F03AtanPositive.hi = N3.frac (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6571b51132a50655
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1591567815041 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2180719346834737437743560943957679035713056337488033917755669344571088705840136695507867537112824111173185413191183961842708426967544313501706618879578899146262809826820096 rfl
  have hInt13 : (36484960364220231858106513388880647234173002123403657721258907854709731010822569809455314364264868663543903971302667769598087491530693947186801769040706339898255084425860571 : Int) * 1099511627776 < ((1591567815041 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23024388333965554961357999721614834436355087417043564961265674189769141526475857377093312173796637898888642054591028584928264448435773213008923043558616300853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS004G013082F03AtanPositive.lo) = N3.frac (1591567815041) 1099511627776 := root129_rdn_cert (1591567815041 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1591567815043 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9095801326349177305725212962984017504129014466987598198940904083131875362339960770498982323916106364451992517848577533956491962497813816682931049301041166716909856564969471 rfl
  have hInt17 : (36484960364249445000422511229465437055946120990335424929524164161586754771605711194572379709583631342285774979784189477045005432253913270095985877606904326857323430491957797 : Int) * 1099511627776 ≤ (1591567815043 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16109306354451115093376347702588495967939129287544000680080439451208354869976033302102197386993355645609834949933635012814480912905503709827698613137154033283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS004G013082F03AtanPositive.hi) = N3.frac (1591567815043) 1099511627776 := root129_rup_cert (1591567815043 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082F03AtanValue.lo = N3.frac (1591567815041) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082F03AtanValue.hi = N3.frac (1591567815043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591567815041 : Int) * 1099511627776 = (1591567815041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082F03AtanPositive.lo) = q11EdgeS004G013082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591567815043 : Int) * 1099511627776 = (1591567815043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082F03AtanPositive.hi) = q11EdgeS004G013082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082F03 : EV := ⟨⟨((1421749554897 : Rat) / 274877906944), ((1421749554899 : Rat) / 274877906944)⟩, ⟨((3821059795749 : Rat) / 2199023255552), ((3821059795751 : Rat) / 2199023255552)⟩, ⟨((1591567815041 : Rat) / 1099511627776), ((1591567815043 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082F03AtU_exact : edge q11EdgeS004G013082F03U q11EdgeS004G013082Y = q11EdgeS004G013082F03 := by
  refine q11Edge082_exact q11EdgeS004G013082F03U q11EdgeS004G013082Y q11EdgeS004G013082F03LogArgument q11EdgeS004G013082F03AtanArgument q11EdgeS004G013082F03LogValue q11EdgeS004G013082F03AtanValue q11EdgeS004G013082F03
    q11EdgeS004G013082F03LogArgument_exact q11EdgeS004G013082F03AtanArgument_exact q11EdgeS004G013082F03LogValue_exact q11EdgeS004G013082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F03U = N3.frac (31474968674943542034549) (5580025277611661005000) := rfl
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
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (31474968674943542034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31474968674943542034549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082F03LogValue.lo = N3.frac (3821059795749) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G013082F03LogValue.hi = N3.frac (3821059795751) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3821059795749 : Int) * (2199023255552 : Int) = (3821059795749 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.lo) = N3.frac (3821059795749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3821059795751 : Int) * (2199023255552 : Int) = (3821059795751 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.hi) = N3.frac (3821059795751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082F03AtanValue.lo = N3.frac (1591567815041) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082F03AtanValue.hi = N3.frac (1591567815043) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3821059795749 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1622036540197 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.lo) - (1 : Rat)) = N3.frac (1622036540197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31474968674943542034549 : Int) * (1622036540197 : Int) * (12270605352036047362413308149760000 : Int) = (51053549292314376446028298201266153 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.lo) - (1 : Rat))) = N3.frac (51053549292314376446028298201266153) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1591567815041 : Int) * (9586410431278162001885396992 : Int) = (9698154957626256911637578125 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082F03AtanValue.lo) = N3.frac (9698154957626256911637578125) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((51053549292314376446028298201266153 : Int) * 9586410431278162001885396992 + (9698154957626256911637578125 : Int) * 12270605352036047362413308149760000) * (12270605352036047362413308149760000 : Int) = (63467187638075985292924398201266153 : Int) * 12270605352036047362413308149760000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F03AtanValue.lo)) = N3.frac (63467187638075985292924398201266153) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3821059795751 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1622036540199 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.hi) - (1 : Rat)) = N3.frac (1622036540199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31474968674943542034549 : Int) * (1622036540199 : Int) * (12270605352036047362413308149760000 : Int) = (51053549292377326383378185285335251 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.hi) - (1 : Rat))) = N3.frac (51053549292377326383378185285335251) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1591567815043 : Int) * (9586410431278162001885396992 : Int) = (9698154957638443831812734375 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082F03AtanValue.hi) = N3.frac (9698154957638443831812734375) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((51053549292377326383378185285335251 : Int) * 9586410431278162001885396992 + (9698154957638443831812734375 : Int) * 12270605352036047362413308149760000) * (12270605352036047362413308149760000 : Int) = (63467187638154534488098485285335251 : Int) * 12270605352036047362413308149760000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F03AtanValue.hi)) = N3.frac (63467187638154534488098485285335251) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12270605352036047362413308149760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5686998219588 : Int) * 12270605352036047362413308149760000 ≤ (63467187638075985292924398201266153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9766025357014402897023879744585728 rfl
  have hInt80 : (63467187638075985292924398201266153 : Int) * 1099511627776 < ((5686998219588 : Int)+1) * 12270605352036047362413308149760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504579995021644465389428405174271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F03AtanValue.lo))) = N3.frac (5686998219588) 1099511627776 := root129_rdn_cert (5686998219588 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12270605352036047362413308149760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5686998219596 : Int)-1) * 12270605352036047362413308149760000 < (63467187638154534488098485285335251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10237541339117284859722022336331775 rfl
  have hInt84 : (63467187638154534488098485285335251 : Int) * 1099511627776 ≤ (5686998219596 : Int) * 12270605352036047362413308149760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2033064012918762502691285813428224 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F03AtanValue.hi))) = N3.frac (5686998219596) 1099511627776 := root129_rup_cert (5686998219596 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082F03.g.lo = N3.frac (1421749554897) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5686998219588 : Int) * 274877906944 = (1421749554897 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F03AtanValue.lo))) = q11EdgeS004G013082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082F03.g.hi = N3.frac (1421749554899) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5686998219596 : Int) * 274877906944 = (1421749554899 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F03AtanValue.hi))) = q11EdgeS004G013082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082F03.l.lo = N3.frac (3821059795749) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3821059795749 : Int) * 2199023255552 = (3821059795749 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.lo) = q11EdgeS004G013082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082F03.l.hi = N3.frac (3821059795751) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3821059795751 : Int) * 2199023255552 = (3821059795751 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F03LogValue.hi) = q11EdgeS004G013082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082F03.a.lo = N3.frac (1591567815041) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1591567815041 : Int) * 1099511627776 = (1591567815041 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082F03AtanValue.lo = q11EdgeS004G013082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082F03.a.hi = N3.frac (1591567815043) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1591567815043 : Int) * 1099511627776 = (1591567815043 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082F03AtanValue.hi = q11EdgeS004G013082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082F03_exact : edge (q11EdgeS004G013082X + frequencyEdge 3) q11EdgeS004G013082Y = q11EdgeS004G013082F03 := by
  rw [q11EdgeS004G013082F03U_exact]
  exact q11EdgeS004G013082F03AtU_exact

end Li2Lean.P0.Q11Data
end
