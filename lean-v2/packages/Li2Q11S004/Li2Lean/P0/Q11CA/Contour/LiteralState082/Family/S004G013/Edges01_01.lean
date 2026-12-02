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
def q11EdgeS004G013082P01U : Rat := ((4926185362099177820087 : Rat) / 2790012638805830502500)
def q11EdgeS004G013082P01LogArgument : Rat := ((28069440419664347040505759172985209340687569 : Rat) / 7784170524696273616771143988759402506250000)
def q11EdgeS004G013082P01AtanArgument : Rat := ((4926185362099177820087 : Rat) / 1949907228025000000000)
theorem q11EdgeS004G013082P01U_exact : q11EdgeS004G013082X - pinnedEdge 1 = q11EdgeS004G013082P01U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (12 : Int) * 5580025277611661005000) * (2790012638805830502500 : Int) = (4926185362099177820087 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 1) = N3.frac (4926185362099177820087) (2790012638805830502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P01U = N3.frac (4926185362099177820087) (2790012638805830502500) := rfl
  have hInt9 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4926185362099177820087 : Int) * 2790012638805830502500 = (4926185362099177820087 : Int) * 2790012638805830502500 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 1) = q11EdgeS004G013082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P01LogArgument_exact : q11EdgeS004G013082P01U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P01LogArgument := by
  have hBridge1 : q11EdgeS004G013082P01U = N3.frac (4926185362099177820087) (2790012638805830502500) := rfl
  have hInt2 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4926185362099177820087 : Int) * (4926185362099177820087 : Int) * (7784170524696273616771143988759402506250000 : Int) = (24267302221760207695105134172985209340687569 : Int) * 2790012638805830502500 * 2790012638805830502500 := rfl
  have hBridge6 : (q11EdgeS004G013082P01U * q11EdgeS004G013082P01U) = N3.frac (24267302221760207695105134172985209340687569) (7784170524696273616771143988759402506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01U ^ 2) = (q11EdgeS004G013082P01U * q11EdgeS004G013082P01U) := pow_two q11EdgeS004G013082P01U
  have hBridge8 : (q11EdgeS004G013082P01U ^ 2) = N3.frac (24267302221760207695105134172985209340687569) (7784170524696273616771143988759402506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24267302221760207695105134172985209340687569 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 7784170524696273616771143988759402506250000) * (7784170524696273616771143988759402506250000 : Int) = (28069440419664347040505759172985209340687569 : Int) * 7784170524696273616771143988759402506250000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P01U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (28069440419664347040505759172985209340687569) (7784170524696273616771143988759402506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P01LogArgument = N3.frac (28069440419664347040505759172985209340687569) (7784170524696273616771143988759402506250000) := rfl
  have hInt23 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28069440419664347040505759172985209340687569 : Int) * 7784170524696273616771143988759402506250000 = (28069440419664347040505759172985209340687569 : Int) * 7784170524696273616771143988759402506250000 := rfl
  have hBridge26 : ((q11EdgeS004G013082P01U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P01AtanArgument_exact : q11EdgeS004G013082P01U / q11EdgeS004G013082Y = q11EdgeS004G013082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P01U = N3.frac (4926185362099177820087) (2790012638805830502500) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4926185362099177820087 : Int) * 1116005055522332201 * (1949907228025000000000 : Int) = (4926185362099177820087 : Int) * 2790012638805830502500 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P01U / q11EdgeS004G013082Y) = N3.frac (4926185362099177820087) (1949907228025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P01AtanArgument = N3.frac (4926185362099177820087) (1949907228025000000000) := rfl
  have hInt10 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4926185362099177820087 : Int) * 1949907228025000000000 = (4926185362099177820087 : Int) * 1949907228025000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P01U / q11EdgeS004G013082Y) = q11EdgeS004G013082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P01LogK : Int := 2
def q11EdgeS004G013082P01LogDown : Rat := ((991199898199 : Rat) / 1099511627776)
def q11EdgeS004G013082P01LogUp : Rat := ((123899987275 : Rat) / 137438953472)
def q11EdgeS004G013082P01LogY : Rat := ((-108311729577 : Rat) / 2090711525975)
theorem q11EdgeS004G013082P01LogK_exact : logRed q11EdgeS004G013082P01LogArgument = q11EdgeS004G013082P01LogK := by
  have hBridge1 : q11EdgeS004G013082P01LogArgument = N3.frac (28069440419664347040505759172985209340687569) (7784170524696273616771143988759402506250000) := rfl
  have hInt2 : (7784170524696273616771143988759402506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (630928809745590952860965173773209991504529 : Int) * 28069440419664347040505759172985209340687569 + (-2275106715354828049699618881977093691375142 : Int) * 7784170524696273616771143988759402506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P01LogArgument.num = (28069440419664347040505759172985209340687569 : Int) ∧ q11EdgeS004G013082P01LogArgument.den = (7784170524696273616771143988759402506250000 : Nat) := N3.canonical hInt2 (630928809745590952860965173773209991504529) (-2275106715354828049699618881977093691375142) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 28069440419664347040505759172985209340687569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28069440419664347040505759172985209340687569 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28069440419664347040505759172985209340687569 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7784170524696273616771143988759402506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7784170524696273616771143988759402506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7784170524696273616771143988759402506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28069440419664347040505759172985209340687569 : Int) * 1 * (31136682098785094467084575955037610025000000 : Int) = (28069440419664347040505759172985209340687569 : Int) * 7784170524696273616771143988759402506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P01LogArgument / pow2z (2 : Int)) = N3.frac (28069440419664347040505759172985209340687569) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (28069440419664347040505759172985209340687569 : Int) * 3 ≤ (4 : Int) * 31136682098785094467084575955037610025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40338407136147336746821026301194812077937293 rfl
  have hBridge42 : (q11EdgeS004G013082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt45 : (2 : Int) * 31136682098785094467084575955037610025000000 ≤ (28069440419664347040505759172985209340687569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21934957061422852187348125608880407972062707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28069440419664347040505759172985209340687569 : Int) - (Nat.log2 7784170524696273616771143988759402506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G013082P01LogDown_exact : rdn (q11EdgeS004G013082P01LogArgument / pow2z q11EdgeS004G013082P01LogK) = q11EdgeS004G013082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogArgument = N3.frac (28069440419664347040505759172985209340687569) (7784170524696273616771143988759402506250000) := rfl
  have hInt10 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28069440419664347040505759172985209340687569 : Int) * 1 * (31136682098785094467084575955037610025000000 : Int) = (28069440419664347040505759172985209340687569 : Int) * 7784170524696273616771143988759402506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P01LogArgument / pow2z q11EdgeS004G013082P01LogK) = N3.frac (28069440419664347040505759172985209340687569) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31136682098785094467084575955037610025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991199898199 : Int) * 31136682098785094467084575955037610025000000 ≤ (28069440419664347040505759172985209340687569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183476705825631635248829355246893263316544 rfl
  have hInt18 : (28069440419664347040505759172985209340687569 : Int) * 1099511627776 < ((991199898199 : Int)+1) * 31136682098785094467084575955037610025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14953205392959462831835746599790716761683455 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P01LogArgument / pow2z q11EdgeS004G013082P01LogK)) = N3.frac (991199898199) 1099511627776 := root129_rdn_cert (991199898199 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P01LogDown = N3.frac (991199898199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991199898199 : Int) * 1099511627776 = (991199898199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P01LogArgument / pow2z q11EdgeS004G013082P01LogK)) = q11EdgeS004G013082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P01LogUp_exact : rup (q11EdgeS004G013082P01LogArgument / pow2z q11EdgeS004G013082P01LogK) = q11EdgeS004G013082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogArgument = N3.frac (28069440419664347040505759172985209340687569) (7784170524696273616771143988759402506250000) := rfl
  have hInt10 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28069440419664347040505759172985209340687569 : Int) * 1 * (31136682098785094467084575955037610025000000 : Int) = (28069440419664347040505759172985209340687569 : Int) * 7784170524696273616771143988759402506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P01LogArgument / pow2z q11EdgeS004G013082P01LogK) = N3.frac (28069440419664347040505759172985209340687569) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31136682098785094467084575955037610025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991199898200 : Int)-1) * 31136682098785094467084575955037610025000000 < (28069440419664347040505759172985209340687569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16183476705825631635248829355246893263316543 rfl
  have hInt18 : (28069440419664347040505759172985209340687569 : Int) * 1099511627776 ≤ (991199898200 : Int) * 31136682098785094467084575955037610025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14953205392959462831835746599790716761683456 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P01LogArgument / pow2z q11EdgeS004G013082P01LogK)) = N3.frac (991199898200) 1099511627776 := root129_rup_cert (991199898200 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P01LogUp = N3.frac (123899987275) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991199898200 : Int) * 137438953472 = (123899987275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P01LogArgument / pow2z q11EdgeS004G013082P01LogK)) = q11EdgeS004G013082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P01LogY_exact : logCoordinate q11EdgeS004G013082P01LogDown = q11EdgeS004G013082P01LogY := by
  have hBridge1 : q11EdgeS004G013082P01LogDown = N3.frac (991199898199) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((991199898199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-108311729577 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P01LogDown - (1 : Rat)) = N3.frac (-108311729577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((991199898199 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2090711525975 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P01LogDown + (1 : Rat)) = N3.frac (2090711525975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-108311729577 : Int) * 1099511627776 * (2090711525975 : Int) = (-108311729577 : Int) * 1099511627776 * (2090711525975 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P01LogDown - (1 : Rat)) / (q11EdgeS004G013082P01LogDown + (1 : Rat))) = N3.frac (-108311729577) (2090711525975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P01LogDown = ((q11EdgeS004G013082P01LogDown - (1 : Rat)) / (q11EdgeS004G013082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P01LogDown = N3.frac (-108311729577) (2090711525975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt23 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-108311729577 : Int) * 2090711525975 = (-108311729577 : Int) * 2090711525975 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P01LogDown = q11EdgeS004G013082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P01LogH0 : Rat := ((122976136199448333445922468880835909955142841660241638958041063692197280286402406881112278921361005675269367344667006865592668 : Rat) / 122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125)
def q11EdgeS004G013082P01LogH1 : Rat := ((28154237375913936582438779013282507360163695715231168561576145518767203338587657845465755664012704301 : Rat) / 84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375)
def q11EdgeS004G013082P01LogH2 : Rat := ((1288602322800032041318762017339608844876204624980692474829851578188360129248 : Rat) / 6430657894401982549056223178279855277823919424912603468053055099510986328125)
def q11EdgeS004G013082P01LogH3 : Rat := ((210608916282030069861249159326334215993701265099287 : Rat) / 1471184630337753711950006364139584528422776155078125)
def q11EdgeS004G013082P01LogH4 : Rat := ((48187404410167494686097236 : Rat) / 432736393799626596870361875)
def q11EdgeS004G013082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P01LogP1 : Rat := ((11731430763961176598929 : Rat) / 4371074684844713099700625)
def q11EdgeS004G013082P01LogP2 : Rat := ((137626467769614715612626627359982719723947041 : Rat) / 19106293900490307947402680053760838031464625390625)
def q11EdgeS004G013082P01LogP3 : Rat := ((1614555377927769411608874316125092771652131233270697145624093319089 : Rat) / 83515037589636137000730171146491626984726226297566278805883832461181640625)
def q11EdgeS004G013082P01LogP4 : Rat := ((18941044630740798114257897114864077602756084136876183123740282208771223986468276172655681 : Rat) / 365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625)
def q11EdgeS004G013082P01LogP5 : Rat := ((222205553682634263335115320142230806844236674791099373887313000531539997114958803819030798300101279653350365649 : Rat) / 1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625)
def q11EdgeS004G013082P01LogP6 : Rat := ((2606789068395482314119224577151009530849101491362600735952499757599412537472750542221946367306978417256175598245425072741524371789921 : Rat) / 6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625)
theorem q11EdgeS004G013082P01LogH6_exact : hsum (q11EdgeS004G013082P01LogY ^ 2) 6 0 = q11EdgeS004G013082P01LogH6 := by
  have hBridge1 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt2 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge6 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge8 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P01LogH5_exact : hsum (q11EdgeS004G013082P01LogY ^ 2) 5 1 = q11EdgeS004G013082P01LogH5 := by
  have hBridge1 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt2 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge6 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge8 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11731430763961176598929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4371074684844713099700625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH6)) = q11EdgeS004G013082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 5 0 q11EdgeS004G013082P01LogH6 q11EdgeS004G013082P01LogH5 q11EdgeS004G013082P01LogH6_exact hBridge32
theorem q11EdgeS004G013082P01LogH4_exact : hsum (q11EdgeS004G013082P01LogY ^ 2) 4 2 = q11EdgeS004G013082P01LogH4 := by
  have hBridge1 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt2 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge6 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge8 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogH4 = N3.frac (48187404410167494686097236) (432736393799626596870361875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48081821533291844096706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11731430763961176598929 : Int) * (1 : Int) * (48081821533291844096706875 : Int) = (11731430763961176598929 : Int) * 4371074684844713099700625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH5) = N3.frac (11731430763961176598929) (48081821533291844096706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48081821533291844096706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432736393799626596870361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48081821533291844096706875 + (11731430763961176598929 : Int) * 9) * (432736393799626596870361875 : Int) = (48187404410167494686097236 : Int) * 9 * 48081821533291844096706875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH5)) = N3.frac (48187404410167494686097236) (432736393799626596870361875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432736393799626596870361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432736393799626596870361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48187404410167494686097236 : Int) * 432736393799626596870361875 = (48187404410167494686097236 : Int) * 432736393799626596870361875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH5)) = q11EdgeS004G013082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 4 1 q11EdgeS004G013082P01LogH5 q11EdgeS004G013082P01LogH4 q11EdgeS004G013082P01LogH5_exact hBridge32
theorem q11EdgeS004G013082P01LogH3_exact : hsum (q11EdgeS004G013082P01LogY ^ 2) 3 3 = q11EdgeS004G013082P01LogH3 := by
  have hBridge1 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt2 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge6 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge8 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogH3 = N3.frac (210608916282030069861249159326334215993701265099287) (1471184630337753711950006364139584528422776155078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P01LogH4 = N3.frac (48187404410167494686097236) (432736393799626596870361875) := rfl
  have hInt19 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432736393799626596870361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210169232905393387421429480591369218346110879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11731430763961176598929 : Int) * (48187404410167494686097236 : Int) * (210169232905393387421429480591369218346110879296875 : Int) = (62811910948097491402811247852142521084340828916 : Int) * 4371074684844713099700625 * 432736393799626596870361875 := rfl
  have hBridge23 : ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH4) = N3.frac (62811910948097491402811247852142521084340828916) (210169232905393387421429480591369218346110879296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210169232905393387421429480591369218346110879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1471184630337753711950006364139584528422776155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210169232905393387421429480591369218346110879296875 + (62811910948097491402811247852142521084340828916 : Int) * 7) * (1471184630337753711950006364139584528422776155078125 : Int) = (210608916282030069861249159326334215993701265099287 : Int) * 7 * 210169232905393387421429480591369218346110879296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH4)) = N3.frac (210608916282030069861249159326334215993701265099287) (1471184630337753711950006364139584528422776155078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1471184630337753711950006364139584528422776155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1471184630337753711950006364139584528422776155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210608916282030069861249159326334215993701265099287 : Int) * 1471184630337753711950006364139584528422776155078125 = (210608916282030069861249159326334215993701265099287 : Int) * 1471184630337753711950006364139584528422776155078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH4)) = q11EdgeS004G013082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 3 2 q11EdgeS004G013082P01LogH4 q11EdgeS004G013082P01LogH3 q11EdgeS004G013082P01LogH4_exact hBridge32
theorem q11EdgeS004G013082P01LogH2_exact : hsum (q11EdgeS004G013082P01LogY ^ 2) 2 4 = q11EdgeS004G013082P01LogH2 := by
  have hBridge1 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt2 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge6 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge8 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogH2 = N3.frac (1288602322800032041318762017339608844876204624980692474829851578188360129248) (6430657894401982549056223178279855277823919424912603468053055099510986328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P01LogH3 = N3.frac (210608916282030069861249159326334215993701265099287) (1471184630337753711950006364139584528422776155078125) := rfl
  have hInt19 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1471184630337753711950006364139584528422776155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6430657894401982549056223178279855277823919424912603468053055099510986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11731430763961176598929 : Int) * (210608916282030069861249159326334215993701265099287 : Int) * (6430657894401982549056223178279855277823919424912603468053055099510986328125 : Int) = (2470743919635531507517381683637789311420739998171781219240558286162863623 : Int) * 4371074684844713099700625 * 1471184630337753711950006364139584528422776155078125 := rfl
  have hBridge23 : ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH3) = N3.frac (2470743919635531507517381683637789311420739998171781219240558286162863623) (6430657894401982549056223178279855277823919424912603468053055099510986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6430657894401982549056223178279855277823919424912603468053055099510986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6430657894401982549056223178279855277823919424912603468053055099510986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6430657894401982549056223178279855277823919424912603468053055099510986328125 + (2470743919635531507517381683637789311420739998171781219240558286162863623 : Int) * 5) * (6430657894401982549056223178279855277823919424912603468053055099510986328125 : Int) = (1288602322800032041318762017339608844876204624980692474829851578188360129248 : Int) * 5 * 6430657894401982549056223178279855277823919424912603468053055099510986328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH3)) = N3.frac (1288602322800032041318762017339608844876204624980692474829851578188360129248) (6430657894401982549056223178279855277823919424912603468053055099510986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6430657894401982549056223178279855277823919424912603468053055099510986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6430657894401982549056223178279855277823919424912603468053055099510986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1288602322800032041318762017339608844876204624980692474829851578188360129248 : Int) * 6430657894401982549056223178279855277823919424912603468053055099510986328125 = (1288602322800032041318762017339608844876204624980692474829851578188360129248 : Int) * 6430657894401982549056223178279855277823919424912603468053055099510986328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH3)) = q11EdgeS004G013082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 2 3 q11EdgeS004G013082P01LogH3 q11EdgeS004G013082P01LogH2 q11EdgeS004G013082P01LogH3_exact hBridge32
theorem q11EdgeS004G013082P01LogH1_exact : hsum (q11EdgeS004G013082P01LogY ^ 2) 1 5 = q11EdgeS004G013082P01LogH1 := by
  have hBridge1 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt2 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge6 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge8 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogH1 = N3.frac (28154237375913936582438779013282507360163695715231168561576145518767203338587657845465755664012704301) (84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P01LogH2 = N3.frac (1288602322800032041318762017339608844876204624980692474829851578188360129248) (6430657894401982549056223178279855277823919424912603468053055099510986328125) := rfl
  have hInt19 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6430657894401982549056223178279855277823919424912603468053055099510986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28108885929117312202684038345255684901672843213175792489506918541066209593067655062371984405517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11731430763961176598929 : Int) * (1288602322800032041318762017339608844876204624980692474829851578188360129248 : Int) * (28108885929117312202684038345255684901672843213175792489506918541066209593067655062371984405517578125 : Int) = (15117148932208126584913556008940819496950834018458690689742325900331248506667594364590419498375392 : Int) * 4371074684844713099700625 * 6430657894401982549056223178279855277823919424912603468053055099510986328125 := rfl
  have hBridge23 : ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH2) = N3.frac (15117148932208126584913556008940819496950834018458690689742325900331248506667594364590419498375392) (28108885929117312202684038345255684901672843213175792489506918541066209593067655062371984405517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28108885929117312202684038345255684901672843213175792489506918541066209593067655062371984405517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28108885929117312202684038345255684901672843213175792489506918541066209593067655062371984405517578125 + (15117148932208126584913556008940819496950834018458690689742325900331248506667594364590419498375392 : Int) * 3) * (84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375 : Int) = (28154237375913936582438779013282507360163695715231168561576145518767203338587657845465755664012704301 : Int) * 3 * 28108885929117312202684038345255684901672843213175792489506918541066209593067655062371984405517578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH2)) = N3.frac (28154237375913936582438779013282507360163695715231168561576145518767203338587657845465755664012704301) (84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28154237375913936582438779013282507360163695715231168561576145518767203338587657845465755664012704301 : Int) * 84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375 = (28154237375913936582438779013282507360163695715231168561576145518767203338587657845465755664012704301 : Int) * 84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH2)) = q11EdgeS004G013082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 1 4 q11EdgeS004G013082P01LogH2 q11EdgeS004G013082P01LogH1 q11EdgeS004G013082P01LogH2_exact hBridge32
theorem q11EdgeS004G013082P01LogH0_exact : hsum (q11EdgeS004G013082P01LogY ^ 2) 0 6 = q11EdgeS004G013082P01LogH0 := by
  have hBridge1 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt2 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge6 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge8 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P01LogH0 = N3.frac (122976136199448333445922468880835909955142841660241638958041063692197280286402406881112278921361005675269367344667006865592668) (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P01LogH1 = N3.frac (28154237375913936582438779013282507360163695715231168561576145518767203338587657845465755664012704301) (84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375) := rfl
  have hInt19 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11731430763961176598929 : Int) * (28154237375913936582438779013282507360163695715231168561576145518767203338587657845465755664012704301 : Int) * (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 : Int) = (110096495495887448330024689635967163898381534523375256542659332668953410581056466355435975018026950050882153607894316764543 : Int) * 4371074684844713099700625 * 84326657787351936608052115035767054705018529639527377468520755623198628779202965187115953216552734375 := rfl
  have hBridge23 : ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH1) = N3.frac (110096495495887448330024689635967163898381534523375256542659332668953410581056466355435975018026950050882153607894316764543) (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 + (110096495495887448330024689635967163898381534523375256542659332668953410581056466355435975018026950050882153607894316764543 : Int) * 1) * (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 : Int) = (122976136199448333445922468880835909955142841660241638958041063692197280286402406881112278921361005675269367344667006865592668 : Int) * 1 * 122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH1)) = N3.frac (122976136199448333445922468880835909955142841660241638958041063692197280286402406881112278921361005675269367344667006865592668) (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122976136199448333445922468880835909955142841660241638958041063692197280286402406881112278921361005675269367344667006865592668 : Int) * 122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 = (122976136199448333445922468880835909955142841660241638958041063692197280286402406881112278921361005675269367344667006865592668 : Int) * 122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P01LogY ^ 2) * q11EdgeS004G013082P01LogH1)) = q11EdgeS004G013082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 0 5 q11EdgeS004G013082P01LogH1 q11EdgeS004G013082P01LogH0 q11EdgeS004G013082P01LogH1_exact hBridge32
theorem q11EdgeS004G013082P01LogP0_exact : (q11EdgeS004G013082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P01LogP0 := by
  have hBridge1 : q11EdgeS004G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P01LogP1_exact : (q11EdgeS004G013082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P01LogP1 := by
  have hBridge1 : q11EdgeS004G013082P01LogP1 = N3.frac (11731430763961176598929) (4371074684844713099700625) := rfl
  have hBridge2 : q11EdgeS004G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt4 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge8 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge10 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11731430763961176598929 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 1 * 4371074684844713099700625 := rfl
  have hBridge15 : (q11EdgeS004G013082P01LogP0 * (q11EdgeS004G013082P01LogY ^ 2)) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11731430763961176598929 : Int) * 4371074684844713099700625 = (11731430763961176598929 : Int) * 4371074684844713099700625 := rfl
  have hBridge19 : (q11EdgeS004G013082P01LogP0 * (q11EdgeS004G013082P01LogY ^ 2)) = q11EdgeS004G013082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 0 q11EdgeS004G013082P01LogP0 q11EdgeS004G013082P01LogP1 q11EdgeS004G013082P01LogP0_exact hBridge19
theorem q11EdgeS004G013082P01LogP2_exact : (q11EdgeS004G013082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P01LogP2 := by
  have hBridge1 : q11EdgeS004G013082P01LogP2 = N3.frac (137626467769614715612626627359982719723947041) (19106293900490307947402680053760838031464625390625) := rfl
  have hBridge2 : q11EdgeS004G013082P01LogP1 = N3.frac (11731430763961176598929) (4371074684844713099700625) := rfl
  have hBridge3 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt4 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge8 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge10 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge9.trans hBridge8
  have hInt11 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19106293900490307947402680053760838031464625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11731430763961176598929 : Int) * (11731430763961176598929 : Int) * (19106293900490307947402680053760838031464625390625 : Int) = (137626467769614715612626627359982719723947041 : Int) * 4371074684844713099700625 * 4371074684844713099700625 := rfl
  have hBridge15 : (q11EdgeS004G013082P01LogP1 * (q11EdgeS004G013082P01LogY ^ 2)) = N3.frac (137626467769614715612626627359982719723947041) (19106293900490307947402680053760838031464625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19106293900490307947402680053760838031464625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19106293900490307947402680053760838031464625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137626467769614715612626627359982719723947041 : Int) * 19106293900490307947402680053760838031464625390625 = (137626467769614715612626627359982719723947041 : Int) * 19106293900490307947402680053760838031464625390625 := rfl
  have hBridge19 : (q11EdgeS004G013082P01LogP1 * (q11EdgeS004G013082P01LogY ^ 2)) = q11EdgeS004G013082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 1 q11EdgeS004G013082P01LogP1 q11EdgeS004G013082P01LogP2 q11EdgeS004G013082P01LogP1_exact hBridge19
theorem q11EdgeS004G013082P01LogP3_exact : (q11EdgeS004G013082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P01LogP3 := by
  have hBridge1 : q11EdgeS004G013082P01LogP3 = N3.frac (1614555377927769411608874316125092771652131233270697145624093319089) (83515037589636137000730171146491626984726226297566278805883832461181640625) := rfl
  have hBridge2 : q11EdgeS004G013082P01LogP2 = N3.frac (137626467769614715612626627359982719723947041) (19106293900490307947402680053760838031464625390625) := rfl
  have hBridge3 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt4 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge8 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge10 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge9.trans hBridge8
  have hInt11 : (19106293900490307947402680053760838031464625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83515037589636137000730171146491626984726226297566278805883832461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137626467769614715612626627359982719723947041 : Int) * (11731430763961176598929 : Int) * (83515037589636137000730171146491626984726226297566278805883832461181640625 : Int) = (1614555377927769411608874316125092771652131233270697145624093319089 : Int) * 19106293900490307947402680053760838031464625390625 * 4371074684844713099700625 := rfl
  have hBridge15 : (q11EdgeS004G013082P01LogP2 * (q11EdgeS004G013082P01LogY ^ 2)) = N3.frac (1614555377927769411608874316125092771652131233270697145624093319089) (83515037589636137000730171146491626984726226297566278805883832461181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83515037589636137000730171146491626984726226297566278805883832461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83515037589636137000730171146491626984726226297566278805883832461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1614555377927769411608874316125092771652131233270697145624093319089 : Int) * 83515037589636137000730171146491626984726226297566278805883832461181640625 = (1614555377927769411608874316125092771652131233270697145624093319089 : Int) * 83515037589636137000730171146491626984726226297566278805883832461181640625 := rfl
  have hBridge19 : (q11EdgeS004G013082P01LogP2 * (q11EdgeS004G013082P01LogY ^ 2)) = q11EdgeS004G013082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 2 q11EdgeS004G013082P01LogP2 q11EdgeS004G013082P01LogP3 q11EdgeS004G013082P01LogP2_exact hBridge19
theorem q11EdgeS004G013082P01LogP4_exact : (q11EdgeS004G013082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P01LogP4 := by
  have hBridge1 : q11EdgeS004G013082P01LogP4 = N3.frac (18941044630740798114257897114864077602756084136876183123740282208771223986468276172655681) (365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625) := rfl
  have hBridge2 : q11EdgeS004G013082P01LogP3 = N3.frac (1614555377927769411608874316125092771652131233270697145624093319089) (83515037589636137000730171146491626984726226297566278805883832461181640625) := rfl
  have hBridge3 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt4 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge8 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge10 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge9.trans hBridge8
  have hInt11 : (83515037589636137000730171146491626984726226297566278805883832461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1614555377927769411608874316125092771652131233270697145624093319089 : Int) * (11731430763961176598929 : Int) * (365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625 : Int) = (18941044630740798114257897114864077602756084136876183123740282208771223986468276172655681 : Int) * 83515037589636137000730171146491626984726226297566278805883832461181640625 * 4371074684844713099700625 := rfl
  have hBridge15 : (q11EdgeS004G013082P01LogP3 * (q11EdgeS004G013082P01LogY ^ 2)) = N3.frac (18941044630740798114257897114864077602756084136876183123740282208771223986468276172655681) (365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18941044630740798114257897114864077602756084136876183123740282208771223986468276172655681 : Int) * 365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625 = (18941044630740798114257897114864077602756084136876183123740282208771223986468276172655681 : Int) * 365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625 := rfl
  have hBridge19 : (q11EdgeS004G013082P01LogP3 * (q11EdgeS004G013082P01LogY ^ 2)) = q11EdgeS004G013082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 3 q11EdgeS004G013082P01LogP3 q11EdgeS004G013082P01LogP4 q11EdgeS004G013082P01LogP3_exact hBridge19
theorem q11EdgeS004G013082P01LogP5_exact : (q11EdgeS004G013082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P01LogP5 := by
  have hBridge1 : q11EdgeS004G013082P01LogP5 = N3.frac (222205553682634263335115320142230806844236674791099373887313000531539997114958803819030798300101279653350365649) (1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625) := rfl
  have hBridge2 : q11EdgeS004G013082P01LogP4 = N3.frac (18941044630740798114257897114864077602756084136876183123740282208771223986468276172655681) (365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625) := rfl
  have hBridge3 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt4 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge8 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge10 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge9.trans hBridge8
  have hInt11 : (365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18941044630740798114257897114864077602756084136876183123740282208771223986468276172655681 : Int) * (11731430763961176598929 : Int) * (1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625 : Int) = (222205553682634263335115320142230806844236674791099373887313000531539997114958803819030798300101279653350365649 : Int) * 365050466611913145489403095392930972748997963807477824539050890143717007702177338472363433837890625 * 4371074684844713099700625 := rfl
  have hBridge15 : (q11EdgeS004G013082P01LogP4 * (q11EdgeS004G013082P01LogY ^ 2)) = N3.frac (222205553682634263335115320142230806844236674791099373887313000531539997114958803819030798300101279653350365649) (1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222205553682634263335115320142230806844236674791099373887313000531539997114958803819030798300101279653350365649 : Int) * 1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625 = (222205553682634263335115320142230806844236674791099373887313000531539997114958803819030798300101279653350365649 : Int) * 1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625 := rfl
  have hBridge19 : (q11EdgeS004G013082P01LogP4 * (q11EdgeS004G013082P01LogY ^ 2)) = q11EdgeS004G013082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 4 q11EdgeS004G013082P01LogP4 q11EdgeS004G013082P01LogP5 q11EdgeS004G013082P01LogP4_exact hBridge19
theorem q11EdgeS004G013082P01LogP6_exact : (q11EdgeS004G013082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P01LogP6 := by
  have hBridge1 : q11EdgeS004G013082P01LogP6 = N3.frac (2606789068395482314119224577151009530849101491362600735952499757599412537472750542221946367306978417256175598245425072741524371789921) (6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625) := rfl
  have hBridge2 : q11EdgeS004G013082P01LogP5 = N3.frac (222205553682634263335115320142230806844236674791099373887313000531539997114958803819030798300101279653350365649) (1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625) := rfl
  have hBridge3 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hInt4 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge8 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge10 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge9.trans hBridge8
  have hInt11 : (1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222205553682634263335115320142230806844236674791099373887313000531539997114958803819030798300101279653350365649 : Int) * (11731430763961176598929 : Int) * (6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625 : Int) = (2606789068395482314119224577151009530849101491362600735952499757599412537472750542221946367306978417256175598245425072741524371789921 : Int) * 1595662853298083714254447327158440815470707274359977450668810446227640608776900654737101856446012710717123184299468994140625 * 4371074684844713099700625 := rfl
  have hBridge15 : (q11EdgeS004G013082P01LogP5 * (q11EdgeS004G013082P01LogY ^ 2)) = N3.frac (2606789068395482314119224577151009530849101491362600735952499757599412537472750542221946367306978417256175598245425072741524371789921) (6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2606789068395482314119224577151009530849101491362600735952499757599412537472750542221946367306978417256175598245425072741524371789921 : Int) * 6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625 = (2606789068395482314119224577151009530849101491362600735952499757599412537472750542221946367306978417256175598245425072741524371789921 : Int) * 6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625 := rfl
  have hBridge19 : (q11EdgeS004G013082P01LogP5 * (q11EdgeS004G013082P01LogY ^ 2)) = q11EdgeS004G013082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01LogY ^ 2) 5 q11EdgeS004G013082P01LogP5 q11EdgeS004G013082P01LogP6 q11EdgeS004G013082P01LogP5_exact hBridge19
def q11EdgeS004G013082P01LogPositive : QI := ⟨((176277717833 : Rat) / 137438953472), ((705110871333 : Rat) / 549755813888)⟩
theorem q11EdgeS004G013082P01LogPositive_exact : logPos q11EdgeS004G013082P01LogArgument q11EdgeS004G013082P01LogK = q11EdgeS004G013082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P01LogArgument q11EdgeS004G013082P01LogK q11EdgeS004G013082P01LogDown q11EdgeS004G013082P01LogUp q11EdgeS004G013082P01LogY q11EdgeS004G013082P01LogH0 q11EdgeS004G013082P01LogP6 q11EdgeS004G013082P01LogPositive
    q11EdgeS004G013082P01LogDown_exact q11EdgeS004G013082P01LogUp_exact q11EdgeS004G013082P01LogY_exact q11EdgeS004G013082P01LogH0_exact q11EdgeS004G013082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P01LogDown = N3.frac (991199898199) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P01LogUp = N3.frac (123899987275) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G013082P01LogY = N3.frac (-108311729577) (2090711525975) := rfl
  have hBridge7 : q11EdgeS004G013082P01LogH0 = N3.frac (122976136199448333445922468880835909955142841660241638958041063692197280286402406881112278921361005675269367344667006865592668) (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125) := rfl
  have hBridge8 : q11EdgeS004G013082P01LogP6 = N3.frac (2606789068395482314119224577151009530849101491362600735952499757599412537472750542221946367306978417256175598245425072741524371789921) (6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (991199898199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991199898198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2090711525975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090711525974 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-108311729577 : Int) * 1 < (0 : Int) * 2090711525975 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108311729576 rfl
  have hBridge16 : q11EdgeS004G013082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082P01LogY) = N3.frac (108311729577) (2090711525975) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108311729577) (2090711525975))
  have hInt18 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-108311729577 : Int) * (122976136199448333445922468880835909955142841660241638958041063692197280286402406881112278921361005675269367344667006865592668 : Int) * (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 : Int) = (-13319758008458968428778079002729296916772153666311422111298611740290704987315690604308957143504650495492537992467447400740075442249941436 : Int) * 2090711525975 * 122866039703952445997592444191199942791244460125718263701498404359528326875821350414756842946342978725218485191059112548828125 := rfl
  have hBridge22 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0) = N3.frac (-13319758008458968428778079002729296916772153666311422111298611740290704987315690604308957143504650495492537992467447400740075442249941436) (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13319758008458968428778079002729296916772153666311422111298611740290704987315690604308957143504650495492537992467447400740075442249941436 : Int) * (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 : Int) = (-26639516016917936857556158005458593833544307332622844222597223480581409974631381208617914287009300990985075984934894801480150884499882872 : Int) * 1 * 256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) = N3.frac (-26639516016917936857556158005458593833544307332622844222597223480581409974631381208617914287009300990985075984934894801480150884499882872) (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14582214266499764485614105394002334487836324243745444314316684151652344868906263847265495562218640468518544871000078785274872221775126690764306485652923583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108311729577 : Int) * (2606789068395482314119224577151009530849101491362600735952499757599412537472750542221946367306978417256175598245425072741524371789921 : Int) * (14582214266499764485614105394002334487836324243745444314316684151652344868906263847265495562218640468518544871000078785274872221775126690764306485652923583984375 : Int) = (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417 : Int) * 2090711525975 * 6974761503598336943976872597775000883972119674364270619214920287923412862126417132890793653442990733220179147436614487751567302532255649566650390625 := rfl
  have hBridge32 : ((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) = N3.frac (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417) (14582214266499764485614105394002334487836324243745444314316684151652344868906263847265495562218640468518544871000078785274872221775126690764306485652923583984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2090711525975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-108311729577 : Int) * (-108311729577 : Int) * (4371074684844713099700625 : Int) = (11731430763961176598929 : Int) * 2090711525975 * 2090711525975 := rfl
  have hBridge37 : (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) = N3.frac (11731430763961176598929) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082P01LogY ^ 2) = (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogY) := pow_two q11EdgeS004G013082P01LogY
  have hBridge39 : (q11EdgeS004G013082P01LogY ^ 2) = N3.frac (11731430763961176598929) (4371074684844713099700625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4371074684844713099700625 - (11731430763961176598929 : Int) * 1) * (4371074684844713099700625 : Int) = (4359343254080751923101696 : Int) * 1 * 4371074684844713099700625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2)) = N3.frac (4359343254080751923101696) (4371074684844713099700625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14582214266499764485614105394002334487836324243745444314316684151652344868906263847265495562218640468518544871000078785274872221775126690764306485652923583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4371074684844713099700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14543077383836601674492185779765114453926358354174727907128212325349292241733482808780928559854376099949065995395125230600036955102757519360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4359343254080751923101696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417 : Int) * 4371074684844713099700625 * (14543077383836601674492185779765114453926358354174727907128212325349292241733482808780928559854376099949065995395125230600036955102757519360000000000000000000000 : Int) = (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417 : Int) * 14582214266499764485614105394002334487836324243745444314316684151652344868906263847265495562218640468518544871000078785274872221775126690764306485652923583984375 * (4359343254080751923101696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))) = N3.frac (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417) (14543077383836601674492185779765114453926358354174727907128212325349292241733482808780928559854376099949065995395125230600036955102757519360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14543077383836601674492185779765114453926358354174727907128212325349292241733482808780928559854376099949065995395125230600036955102757519360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417 : Int) * (7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000 : Int) = (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417 : Int) * 1 * 14543077383836601674492185779765114453926358354174727907128212325349292241733482808780928559854376099949065995395125230600036955102757519360000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2)))) = N3.frac (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417) (7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G013082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G013082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((123899987275 : Int) * 1099511627776 - (991199898199 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G013082P01LogUp - q11EdgeS004G013082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991199898199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (991199898199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (991199898199 : Int) = (1 : Int) * 1099511627776 * (991199898199 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082P01LogUp - q11EdgeS004G013082P01LogDown) / q11EdgeS004G013082P01LogDown) = N3.frac (1) (991199898199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15997385122220261841941404357741625899318994189592200697841033557884221465906831089659021415839813709943972594934637753660040650613033271296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26639516016917936857556158005458593833544307332622844222597223480581409974631381208617914287009300990985075984934894801480150884499882872 : Int) * 7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000 - (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417 : Int) * 256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875) * (15997385122220261841941404357741625899318994189592200697841033557884221465906831089659021415839813709943972594934637753660040650613033271296000000000000000000000 : Int) = (-1659011349147534193452973987050876351961424543144668160607408090142728877559717177856866390874062758217910547841296274699367164641042715827737440878677244261959 : Int) * 256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 * 7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) = N3.frac (-1659011349147534193452973987050876351961424543144668160607408090142728877559717177856866390874062758217910547841296274699367164641042715827737440878677244261959) (15997385122220261841941404357741625899318994189592200697841033557884221465906831089659021415839813709943972594934637753660040650613033271296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15997385122220261841941404357741625899318994189592200697841033557884221465906831089659021415839813709943972594934637753660040650613033271296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3199477024444052368388280871548325179863798837918440139568206711576844293181366217931804283167962741988794518986927550732008130122606654259200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1659011349147534193452973987050876351961424543144668160607408090142728877559717177856866390874062758217910547841296274699367164641042715827737440878677244261959 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15997385122220261841941404357741625899318994189592200697841033557884221465906831089659021415839813709943972594934637753660040650613033271296000000000000000000000) * (3199477024444052368388280871548325179863798837918440139568206711576844293181366217931804283167962741988794518986927550732008130122606654259200000000000000000000 : Int) = (4103614687689929400000536016558207598330543737965888109790108173865604518502995316877759404602007536552760480391117892130460966880499684666976612267766320985381 : Int) * 15997385122220261841941404357741625899318994189592200697841033557884221465906831089659021415839813709943972594934637753660040650613033271296000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) + ((q11EdgeS004G013082P01LogK : Rat) * L2.lo)) = N3.frac (4103614687689929400000536016558207598330543737965888109790108173865604518502995316877759404602007536552760480391117892130460966880499684666976612267766320985381) (3199477024444052368388280871548325179863798837918440139568206711576844293181366217931804283167962741988794518986927550732008130122606654259200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26639516016917936857556158005458593833544307332622844222597223480581409974631381208617914287009300990985075984934894801480150884499882872 : Int) * 7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000 + (282345832640331237695367621337312317397877519925893412163908335262265621452811935735523575650350960074826361730384676156195541776064730806193417 : Int) * 256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875) * (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Int) = (-8295056745737664755656551847967152461719453294852358049731602081058576781815210119440659992507727609570888431485359727316877754742338142836768130969308485054621 : Int) * 256877445359955355610460280171113657059415406098705471446287180872537060813787059857121478274922144096328499389077136623389720916748046875 * 7271538691918300837246092889882557226963179177087363953564106162674646120866741404390464279927188049974532997697562615300018477551378759680000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) = N3.frac (-8295056745737664755656551847967152461719453294852358049731602081058576781815210119440659992507727609570888431485359727316877754742338142836768130969308485054621) (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991199898199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8295056745737664755656551847967152461719453294852358049731602081058576781815210119440659992507727609570888431485359727316877754742338142836768130969308485054621 : Int) * 991199898199 + (1 : Int) * 79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000) * (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Int) = (-8295056745656967687631790416168882142627014954027186030672585015162489722617288589237730360105856528838365269458210533914448147872850035316768130969308485054621 : Int) * 79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 * 991199898199 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) + ((q11EdgeS004G013082P01LogUp - q11EdgeS004G013082P01LogDown) / q11EdgeS004G013082P01LogDown)) = N3.frac (-8295056745656967687631790416168882142627014954027186030672585015162489722617288589237730360105856528838365269458210533914448147872850035316768130969308485054621) (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8295056745656967687631790416168882142627014954027186030672585015162489722617288589237730360105856528838365269458210533914448147872850035316768130969308485054621 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000) * (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Int) = (102590367192328938279806453784262892193863115254420773776110349724087189634734590557569428923973713986966789693684616279943351573294202038032934786624366093602659 : Int) * 79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) + ((q11EdgeS004G013082P01LogUp - q11EdgeS004G013082P01LogDown) / q11EdgeS004G013082P01LogDown)) + ((q11EdgeS004G013082P01LogK : Rat) * L2.hi)) = N3.frac (102590367192328938279806453784262892193863115254420773776110349724087189634734590557569428923973713986966789693684616279943351573294202038032934786624366093602659) (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3199477024444052368388280871548325179863798837918440139568206711576844293181366217931804283167962741988794518986927550732008130122606654259200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1410221742664 : Int) * 3199477024444052368388280871548325179863798837918440139568206711576844293181366217931804283167962741988794518986927550732008130122606654259200000000000000000000 ≤ (4103614687689929400000536016558207598330543737965888109790108173865604518502995316877759404602007536552760480391117892130460966880499684666976612267766320985381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2535287038510415168453854455270086053556510834361790660815463917479491127802326846742151330483883774725156280275344142290605208830601472544958362227171609542656 rfl
  have hInt115 : (4103614687689929400000536016558207598330543737965888109790108173865604518502995316877759404602007536552760480391117892130460966880499684666976612267766320985381 : Int) * 1099511627776 < ((1410221742664 : Int)+1) * 3199477024444052368388280871548325179863798837918440139568206711576844293181366217931804283167962741988794518986927550732008130122606654259200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 664189985933637199934426416278239126307288003556649478752742794097353165379039371189652952684078967263638238711583408441402921292005181714241637772828390457343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) + ((q11EdgeS004G013082P01LogK : Rat) * L2.lo))) = N3.frac (1410221742664) 1099511627776 := root129_rdn_cert (1410221742664 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1410221742666 : Int)-1) * 79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 < (102590367192328938279806453784262892193863115254420773776110349724087189634734590557569428923973713986966789693684616279943351573294202038032934786624366093602659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72129444883781149605903930647388497205867985591487571210578621246563414752312025912185793415374423247597849445646648010497751337254573120611995841201977251856383 rfl
  have hInt119 : (102590367192328938279806453784262892193863115254420773776110349724087189634734590557569428923973713986966789693684616279943351573294202038032934786624366093602659 : Int) * 1099511627776 ≤ (1410221742666 : Int) * 79986925611101309209707021788708129496594970947961003489205167789421107329534155448295107079199068549719862974673188768300203253065166356480000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7857480727320159603803091141319632290726985356473432278626546542857692577222129536109313663824645302122013529026540757802451915810593235868004158798022748143616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) + ((q11EdgeS004G013082P01LogUp - q11EdgeS004G013082P01LogDown) / q11EdgeS004G013082P01LogDown)) + ((q11EdgeS004G013082P01LogK : Rat) * L2.hi))) = N3.frac (1410221742666) 1099511627776 := root129_rup_cert (1410221742666 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082P01LogPositive.lo = N3.frac (176277717833) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G013082P01LogPositive.hi = N3.frac (705110871333) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1410221742664 : Int) * 137438953472 = (176277717833 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) + ((q11EdgeS004G013082P01LogK : Rat) * L2.lo))) = q11EdgeS004G013082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1410221742666 : Int) * 549755813888 = (705110871333 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082P01LogY * q11EdgeS004G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P01LogY) * q11EdgeS004G013082P01LogP6) / ((1 : Rat) - (q11EdgeS004G013082P01LogY ^ 2))))) + ((q11EdgeS004G013082P01LogUp - q11EdgeS004G013082P01LogDown) / q11EdgeS004G013082P01LogDown)) + ((q11EdgeS004G013082P01LogK : Rat) * L2.hi))) = q11EdgeS004G013082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082P01LogValue : QI := ⟨((176277717833 : Rat) / 137438953472), ((705110871333 : Rat) / 549755813888)⟩
theorem q11EdgeS004G013082P01LogValue_exact : logI q11EdgeS004G013082P01LogArgument = q11EdgeS004G013082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P01LogArgument q11EdgeS004G013082P01LogK q11EdgeS004G013082P01LogPositive q11EdgeS004G013082P01LogValue q11EdgeS004G013082P01LogK_exact q11EdgeS004G013082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P01LogArgument = N3.frac (28069440419664347040505759172985209340687569) (7784170524696273616771143988759402506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7784170524696273616771143988759402506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7784170524696273616771143988759402506249999 rfl
  have hInt7 : (0 : Int) * 7784170524696273616771143988759402506250000 < (28069440419664347040505759172985209340687569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28069440419664347040505759172985209340687568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P01LogPositive.lo = N3.frac (176277717833) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G013082P01LogPositive.hi = N3.frac (705110871333) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G013082P01LogValue.lo = N3.frac (176277717833) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G013082P01LogValue.hi = N3.frac (705110871333) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176277717833 : Int) * 137438953472 = (176277717833 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G013082P01LogPositive.lo = q11EdgeS004G013082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (705110871333 : Int) * 549755813888 = (705110871333 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G013082P01LogPositive.hi = q11EdgeS004G013082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P01AtanMagnitude : Rat := ((4926185362099177820087 : Rat) / 1949907228025000000000)
def q11EdgeS004G013082P01AtanReduced : Rat := ((1949907228025000000000 : Rat) / 4926185362099177820087)
def q11EdgeS004G013082P01AtanRatio : Rat := ((-1026370906049177820087 : Rat) / 11802277952223355640174)
def q11EdgeS004G013082P01AtanDown : Rat := ((-95617706191 : Rat) / 1099511627776)
def q11EdgeS004G013082P01AtanUp : Rat := ((-47808853095 : Rat) / 549755813888)
def q11EdgeS004G013082P01AtanIndex : Nat := 2
theorem q11EdgeS004G013082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P01AtanArgument = q11EdgeS004G013082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P01AtanArgument = N3.frac (4926185362099177820087) (1949907228025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1949907228025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949907228024999999999 rfl
  have hInt5 : (0 : Int) * 1949907228025000000000 ≤ (4926185362099177820087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4926185362099177820087 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P01AtanMagnitude = N3.frac (4926185362099177820087) (1949907228025000000000) := rfl
  have hInt8 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4926185362099177820087 : Int) * 1949907228025000000000 = (4926185362099177820087 : Int) * 1949907228025000000000 := rfl
  have hBridge11 : q11EdgeS004G013082P01AtanArgument = q11EdgeS004G013082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P01AtanMagnitude = q11EdgeS004G013082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P01AtanMagnitude = N3.frac (4926185362099177820087) (1949907228025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1949907228025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949907228024999999999 rfl
  have hInt5 : (1 : Int) * 1949907228025000000000 < (4926185362099177820087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2976278134074177820086 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1949907228025000000000 * (4926185362099177820087 : Int) = (1949907228025000000000 : Int) * 1 * (4926185362099177820087 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P01AtanMagnitude) = N3.frac (1949907228025000000000) (4926185362099177820087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P01AtanReduced = N3.frac (1949907228025000000000) (4926185362099177820087) := rfl
  have hInt14 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1949907228025000000000 : Int) * 4926185362099177820087 = (1949907228025000000000 : Int) * 4926185362099177820087 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P01AtanMagnitude) = q11EdgeS004G013082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P01AtanIndex_exact : atIdx q11EdgeS004G013082P01AtanReduced = q11EdgeS004G013082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P01AtanReduced = N3.frac (1949907228025000000000) (4926185362099177820087) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4926185362099177820087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4926185362099177820086 rfl
  have hInt12 : (1 : Int) * 4926185362099177820087 ≤ (1949907228025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10673072462100822179913 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4926185362099177820087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4926185362099177820086 rfl
  have hInt24 : (3 : Int) * 4926185362099177820087 ≤ (1949907228025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 820701737902466539739 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4926185362099177820087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4926185362099177820086 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1949907228025000000000 : Int) * 8 < (5 : Int) * 4926185362099177820087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9031668986295889100434 rfl
  have hBridge37 : q11EdgeS004G013082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G013082P01AtanIndex]
theorem q11EdgeS004G013082P01AtanRatio_exact : (q11EdgeS004G013082P01AtanReduced - (q11EdgeS004G013082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P01AtanReduced * ((q11EdgeS004G013082P01AtanIndex : Rat) / 4)) = q11EdgeS004G013082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P01AtanReduced = N3.frac (1949907228025000000000) (4926185362099177820087) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G013082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G013082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9852370724198355640174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1949907228025000000000 : Int) * 2 - (1 : Int) * 4926185362099177820087) * (9852370724198355640174 : Int) = (-1026370906049177820087 : Int) * 4926185362099177820087 * 2 := rfl
  have hBridge16 : (q11EdgeS004G013082P01AtanReduced - ((q11EdgeS004G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1026370906049177820087) (9852370724198355640174) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1949907228025000000000 : Int) * (1 : Int) * (4926185362099177820087 : Int) = (974953614012500000000 : Int) * 4926185362099177820087 * 2 := rfl
  have hBridge22 : (q11EdgeS004G013082P01AtanReduced * ((q11EdgeS004G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (974953614012500000000) (4926185362099177820087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4926185362099177820087 + (974953614012500000000 : Int) * 1) * (4926185362099177820087 : Int) = (5901138976111677820087 : Int) * 1 * 4926185362099177820087 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P01AtanReduced * ((q11EdgeS004G013082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5901138976111677820087) (4926185362099177820087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9852370724198355640174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4926185362099177820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11802277952223355640174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5901138976111677820087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1026370906049177820087 : Int) * 4926185362099177820087 * (11802277952223355640174 : Int) = (-1026370906049177820087 : Int) * 9852370724198355640174 * (5901138976111677820087 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P01AtanReduced - ((q11EdgeS004G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P01AtanReduced * ((q11EdgeS004G013082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1026370906049177820087) (11802277952223355640174) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P01AtanRatio = N3.frac (-1026370906049177820087) (11802277952223355640174) := rfl
  have hInt35 : (11802277952223355640174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11802277952223355640174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1026370906049177820087 : Int) * 11802277952223355640174 = (-1026370906049177820087 : Int) * 11802277952223355640174 := rfl
  have hBridge38 : ((q11EdgeS004G013082P01AtanReduced - ((q11EdgeS004G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P01AtanReduced * ((q11EdgeS004G013082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P01AtanDown_exact : rdn q11EdgeS004G013082P01AtanRatio = q11EdgeS004G013082P01AtanDown := by
  have hBridge1 : q11EdgeS004G013082P01AtanRatio = N3.frac (-1026370906049177820087) (11802277952223355640174) := rfl
  have hInt2 : 0 < (11802277952223355640174 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-95617706191 : Int) * 11802277952223355640174 ≤ (-1026370906049177820087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150484739927608180722 rfl
  have hInt4 : (-1026370906049177820087 : Int) * 1099511627776 < ((-95617706191 : Int)+1) * 11802277952223355640174 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3651793212295747459451 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P01AtanRatio) = N3.frac (-95617706191) 1099511627776 := root129_rdn_cert (-95617706191 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95617706191 : Int) * 1099511627776 = (-95617706191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P01AtanRatio) = q11EdgeS004G013082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P01AtanUp_exact : rup q11EdgeS004G013082P01AtanRatio = q11EdgeS004G013082P01AtanUp := by
  have hBridge1 : q11EdgeS004G013082P01AtanRatio = N3.frac (-1026370906049177820087) (11802277952223355640174) := rfl
  have hInt2 : 0 < (11802277952223355640174 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-95617706190 : Int)-1) * 11802277952223355640174 < (-1026370906049177820087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8150484739927608180721 rfl
  have hInt4 : (-1026370906049177820087 : Int) * 1099511627776 ≤ (-95617706190 : Int) * 11802277952223355640174 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3651793212295747459452 rfl
  have hBridge5 : (rup q11EdgeS004G013082P01AtanRatio) = N3.frac (-95617706190) 1099511627776 := root129_rup_cert (-95617706190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P01AtanUp = N3.frac (-47808853095) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95617706190 : Int) * 549755813888 = (-47808853095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P01AtanRatio) = q11EdgeS004G013082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P01AtanH0 : Rat := ((1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G013082P01AtanH1 : Rat := ((350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G013082P01AtanH2 : Rat := ((173978488950217705098126396030272458189005743198739256123062522879414120499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G013082P01AtanH3 : Rat := ((143842854846574333195545333798034139704418001001855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G013082P01AtanH4 : Rat := ((13215899304125865324211607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G013082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P01AtanP1 : Rat := ((9142745737228399728481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G013082P01AtanP2 : Rat := ((83589799615608074456855406906964194522567361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G013082P01AtanP3 : Rat := ((764240284111376848939179444299704251569468884135033309679432708641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G013082P01AtanP4 : Rat := ((6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G013082P01AtanP5 : Rat := ((63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G013082P01AtanP6 : Rat := ((584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G013082P01AtanH6_exact : hsum (-q11EdgeS004G013082P01AtanDown ^ 2) 6 0 = q11EdgeS004G013082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge8 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (-9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P01AtanH5_exact : hsum (-q11EdgeS004G013082P01AtanDown ^ 2) 5 1 = q11EdgeS004G013082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge8 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (-9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9142745737228399728481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH6)) = q11EdgeS004G013082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P01AtanDown ^ 2) 5 0 q11EdgeS004G013082P01AtanH6 q11EdgeS004G013082P01AtanH5 q11EdgeS004G013082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91675a70d4b518d9 : q11EdgeS004G013082P01AtanH4 = N3.frac (13215899304125865324211607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanH4_exact : hsum (-q11EdgeS004G013082P01AtanDown ^ 2) 4 2 = q11EdgeS004G013082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge8 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (-9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P01AtanH4 = N3.frac (13215899304125865324211607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91675a70d4b518d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9142745737228399728481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9142745737228399728481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH5) = N3.frac (-9142745737228399728481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9142745737228399728481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13215899304125865324211607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH5)) = N3.frac (13215899304125865324211607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13215899304125865324211607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13215899304125865324211607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH5)) = q11EdgeS004G013082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P01AtanDown ^ 2) 4 1 q11EdgeS004G013082P01AtanH5 q11EdgeS004G013082P01AtanH4 q11EdgeS004G013082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a257a9b91a592e52 : q11EdgeS004G013082P01AtanH3 = N3.frac (143842854846574333195545333798034139704418001001855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanH3_exact : hsum (-q11EdgeS004G013082P01AtanDown ^ 2) 3 3 = q11EdgeS004G013082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge8 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (-9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P01AtanH3 = N3.frac (143842854846574333195545333798034139704418001001855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a257a9b91a592e52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P01AtanH4 = N3.frac (13215899304125865324211607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91675a70d4b518d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9142745737228399728481 : Int) * (13215899304125865324211607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-120829607026436529517066377268268463074188678967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH4) = N3.frac (-120829607026436529517066377268268463074188678967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-120829607026436529517066377268268463074188678967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143842854846574333195545333798034139704418001001855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH4)) = N3.frac (143842854846574333195545333798034139704418001001855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143842854846574333195545333798034139704418001001855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143842854846574333195545333798034139704418001001855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH4)) = q11EdgeS004G013082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P01AtanDown ^ 2) 3 2 q11EdgeS004G013082P01AtanH4 q11EdgeS004G013082P01AtanH3 q11EdgeS004G013082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9065e2d25b9b68e : q11EdgeS004G013082P01AtanH2 = N3.frac (173978488950217705098126396030272458189005743198739256123062522879414120499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanH2_exact : hsum (-q11EdgeS004G013082P01AtanDown ^ 2) 2 4 = q11EdgeS004G013082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge8 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (-9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P01AtanH2 = N3.frac (173978488950217705098126396030272458189005743198739256123062522879414120499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9065e2d25b9b68e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P01AtanH3 = N3.frac (143842854846574333195545333798034139704418001001855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a257a9b91a592e52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9142745737228399728481 : Int) * (143842854846574333195545333798034139704418001001855 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-187874092568468706124011308655294975583032518389404146195298209711047465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH3) = N3.frac (-187874092568468706124011308655294975583032518389404146195298209711047465) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-187874092568468706124011308655294975583032518389404146195298209711047465 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173978488950217705098126396030272458189005743198739256123062522879414120499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH3)) = N3.frac (173978488950217705098126396030272458189005743198739256123062522879414120499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173978488950217705098126396030272458189005743198739256123062522879414120499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173978488950217705098126396030272458189005743198739256123062522879414120499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH3)) = q11EdgeS004G013082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P01AtanDown ^ 2) 2 3 q11EdgeS004G013082P01AtanH3 q11EdgeS004G013082P01AtanH2 q11EdgeS004G013082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_baa50fa74e450ecf : q11EdgeS004G013082P01AtanH1 = N3.frac (350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanH1_exact : hsum (-q11EdgeS004G013082P01AtanDown ^ 2) 1 5 = q11EdgeS004G013082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge8 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (-9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P01AtanH1 = N3.frac (350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_baa50fa74e450ecf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P01AtanH2 = N3.frac (173978488950217705098126396030272458189005743198739256123062522879414120499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9065e2d25b9b68e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-9142745737228399728481 : Int) * (173978488950217705098126396030272458189005743198739256123062522879414120499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1590641088219041168145582656563198238371176304605611414419622686960251812197681598189329016232019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH2) = N3.frac (-1590641088219041168145582656563198238371176304605611414419622686960251812197681598189329016232019) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1590641088219041168145582656563198238371176304605611414419622686960251812197681598189329016232019 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH2)) = N3.frac (350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH2)) = q11EdgeS004G013082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P01AtanDown ^ 2) 1 4 q11EdgeS004G013082P01AtanH2 q11EdgeS004G013082P01AtanH1 q11EdgeS004G013082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_924c7aafe94cb7bf : q11EdgeS004G013082P01AtanH0 = N3.frac (1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanH0_exact : hsum (-q11EdgeS004G013082P01AtanDown ^ 2) 0 6 = q11EdgeS004G013082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge8 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (-9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P01AtanH0 = N3.frac (1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_924c7aafe94cb7bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P01AtanH1 = N3.frac (350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_baa50fa74e450ecf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-9142745737228399728481 : Int) * (350847219838731122427032998861412900671075069884242095626842242603706002941608009155599415328303021 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3207706923598994206808460948868407358081649923052435671920187251078194044501803667188626580761208769233758236470892041101 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH1) = N3.frac (-3207706923598994206808460948868407358081649923052435671920187251078194044501803667188626580761208769233758236470892041101) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3207706923598994206808460948868407358081649923052435671920187251078194044501803667188626580761208769233758236470892041101 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH1)) = N3.frac (1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P01AtanDown ^ 2)) * q11EdgeS004G013082P01AtanH1)) = q11EdgeS004G013082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P01AtanDown ^ 2) 0 5 q11EdgeS004G013082P01AtanH1 q11EdgeS004G013082P01AtanH0 q11EdgeS004G013082P01AtanH1_exact hBridge33
theorem q11EdgeS004G013082P01AtanP0_exact : (q11EdgeS004G013082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc9ab1a25aedc6e1 : q11EdgeS004G013082P01AtanP1 = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanP1_exact : (q11EdgeS004G013082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P01AtanP1 = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc9ab1a25aedc6e1
  have hBridge2 : q11EdgeS004G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge10 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9142745737228399728481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P01AtanP0 * (q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9142745737228399728481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9142745737228399728481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P01AtanP0 * (q11EdgeS004G013082P01AtanDown ^ 2)) = q11EdgeS004G013082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01AtanDown ^ 2) 0 q11EdgeS004G013082P01AtanP0 q11EdgeS004G013082P01AtanP1 q11EdgeS004G013082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9da171ac3dd5da13 : q11EdgeS004G013082P01AtanP2 = N3.frac (83589799615608074456855406906964194522567361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanP2_exact : (q11EdgeS004G013082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P01AtanP2 = N3.frac (83589799615608074456855406906964194522567361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9da171ac3dd5da13
  have hBridge2 : q11EdgeS004G013082P01AtanP1 = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc9ab1a25aedc6e1
  have hBridge3 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge10 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9142745737228399728481 : Int) * (9142745737228399728481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (83589799615608074456855406906964194522567361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P01AtanP1 * (q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (83589799615608074456855406906964194522567361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83589799615608074456855406906964194522567361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (83589799615608074456855406906964194522567361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P01AtanP1 * (q11EdgeS004G013082P01AtanDown ^ 2)) = q11EdgeS004G013082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01AtanDown ^ 2) 1 q11EdgeS004G013082P01AtanP1 q11EdgeS004G013082P01AtanP2 q11EdgeS004G013082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6230f388c8d07b58 : q11EdgeS004G013082P01AtanP3 = N3.frac (764240284111376848939179444299704251569468884135033309679432708641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanP3_exact : (q11EdgeS004G013082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P01AtanP3 = N3.frac (764240284111376848939179444299704251569468884135033309679432708641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6230f388c8d07b58
  have hBridge2 : q11EdgeS004G013082P01AtanP2 = N3.frac (83589799615608074456855406906964194522567361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9da171ac3dd5da13
  have hBridge3 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge10 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83589799615608074456855406906964194522567361 : Int) * (9142745737228399728481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (764240284111376848939179444299704251569468884135033309679432708641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P01AtanP2 * (q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (764240284111376848939179444299704251569468884135033309679432708641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (764240284111376848939179444299704251569468884135033309679432708641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (764240284111376848939179444299704251569468884135033309679432708641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P01AtanP2 * (q11EdgeS004G013082P01AtanDown ^ 2)) = q11EdgeS004G013082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01AtanDown ^ 2) 2 q11EdgeS004G013082P01AtanP2 q11EdgeS004G013082P01AtanP3 q11EdgeS004G013082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a75e363a0cc7a14 : q11EdgeS004G013082P01AtanP4 = N3.frac (6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanP4_exact : (q11EdgeS004G013082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P01AtanP4 = N3.frac (6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a75e363a0cc7a14
  have hBridge2 : q11EdgeS004G013082P01AtanP3 = N3.frac (764240284111376848939179444299704251569468884135033309679432708641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6230f388c8d07b58
  have hBridge3 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge10 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (764240284111376848939179444299704251569468884135033309679432708641 : Int) * (9142745737228399728481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P01AtanP3 * (q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P01AtanP3 * (q11EdgeS004G013082P01AtanDown ^ 2)) = q11EdgeS004G013082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01AtanDown ^ 2) 3 q11EdgeS004G013082P01AtanP3 q11EdgeS004G013082P01AtanP4 q11EdgeS004G013082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15fd35b9d0098a92 : q11EdgeS004G013082P01AtanP5 = N3.frac (63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanP5_exact : (q11EdgeS004G013082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P01AtanP5 = N3.frac (63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_15fd35b9d0098a92
  have hBridge2 : q11EdgeS004G013082P01AtanP4 = N3.frac (6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a75e363a0cc7a14
  have hBridge3 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge10 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6987254599777511792224456607309927934358526114026790735670453889976539033220714782504321 : Int) * (9142745737228399728481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P01AtanP4 * (q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P01AtanP4 * (q11EdgeS004G013082P01AtanDown ^ 2)) = q11EdgeS004G013082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01AtanDown ^ 2) 4 q11EdgeS004G013082P01AtanP4 q11EdgeS004G013082P01AtanP5 q11EdgeS004G013082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b7158dcc60e9279d : q11EdgeS004G013082P01AtanP6 = N3.frac (584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanP6_exact : (q11EdgeS004G013082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P01AtanP6 = N3.frac (584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b7158dcc60e9279d
  have hBridge2 : q11EdgeS004G013082P01AtanP5 = N3.frac (63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_15fd35b9d0098a92
  have hBridge3 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95617706191 : Int) * (-95617706191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9142745737228399728481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P01AtanDown ^ 2) = (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanDown) := pow_two q11EdgeS004G013082P01AtanDown
  have hBridge10 : (q11EdgeS004G013082P01AtanDown ^ 2) = N3.frac (9142745737228399728481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63882692207045374140244182409978168235750984438644781457693203189025007185957463220481972502098306885609266401 : Int) * (9142745737228399728481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P01AtanP5 * (q11EdgeS004G013082P01AtanDown ^ 2)) = N3.frac (584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P01AtanP5 * (q11EdgeS004G013082P01AtanDown ^ 2)) = q11EdgeS004G013082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P01AtanDown ^ 2) 5 q11EdgeS004G013082P01AtanP5 q11EdgeS004G013082P01AtanP6 q11EdgeS004G013082P01AtanP5_exact hBridge19
def q11EdgeS004G013082P01AtanSeries : QI := ⟨((-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297 : Rat) / (6435 * 2 ^ 520)), ((-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G013082P01AtanShifted : QI := ⟨((793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959 : Rat) / (613689422607421875 * 2 ^ 520)), ((158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G013082P01AtanPositive : QI := ⟨((502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843 : Rat) / (122737884521484375 * 2 ^ 520)), ((2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G013082P01AtanValue : QI := ⟨((328175160057 : Rat) / 274877906944), ((656350320115 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_62e08efc6b4c343f : q11EdgeS004G013082P01AtanSeries.lo = N3.frac (-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f844979cc3418c04 : q11EdgeS004G013082P01AtanSeries.hi = N3.frac (-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanSeries_exact : atser q11EdgeS004G013082P01AtanRatio = q11EdgeS004G013082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P01AtanRatio q11EdgeS004G013082P01AtanDown q11EdgeS004G013082P01AtanUp q11EdgeS004G013082P01AtanH0 q11EdgeS004G013082P01AtanP6 q11EdgeS004G013082P01AtanSeries
    q11EdgeS004G013082P01AtanDown_exact q11EdgeS004G013082P01AtanUp_exact q11EdgeS004G013082P01AtanH0_exact q11EdgeS004G013082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P01AtanDown = N3.frac (-95617706191) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P01AtanUp = N3.frac (-47808853095) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082P01AtanH0 = N3.frac (1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_924c7aafe94cb7bf
  have hBridge7 : q11EdgeS004G013082P01AtanP6 = N3.frac (584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b7158dcc60e9279d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-95617706191 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95617706190 rfl
  have hBridge11 : q11EdgeS004G013082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-95617706191 : Int) * (1275005982729420757672871529192622470435122717527413203179256194236542378853834587674485823292907017791538311890039117180019 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-121913147448388974258781238769629054822850147931565681649848305886426536736966166937972615398615927361473319992221882206016077197797629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanH0) = N3.frac (-121913147448388974258781238769629054822850147931565681649848305886426536736966166937972615398615927361473319992221882206016077197797629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G013082P01AtanDown) = N3.frac (95617706191) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-95617706191) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (95617706191 : Int) * (584063211858638005341011996956757113977959973820156177372536103598877900632779438082787603654484145190756428530883051709245996066881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (55846784588471035820123173887617387856493676026293745241740839506457444819987997294306061420491422874517533832310465408116144010066169043760271 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G013082P01AtanDown) * q11EdgeS004G013082P01AtanP6) = N3.frac (55846784588471035820123173887617387856493676026293745241740839506457444819987997294306061420491422874517533832310465408116144010066169043760271) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (55846784588471035820123173887617387856493676026293745241740839506457444819987997294306061420491422874517533832310465408116144010066169043760271 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (55846784588471035820123173887617387856493676026293745241740839506457444819987997294306061420491422874517533832310465408116144010066169043760271 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G013082P01AtanDown) * q11EdgeS004G013082P01AtanP6) / (13 : Rat)) = N3.frac (55846784588471035820123173887617387856493676026293745241740839506457444819987997294306061420491422874517533832310465408116144010066169043760271) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-121913147448388974258781238769629054822850147931565681649848305886426536736966166937972615398615927361473319992221882206016077197797629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (55846784588471035820123173887617387856493676026293745241740839506457444819987997294306061420491422874517533832310465408116144010066169043760271 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanH0) - (((-q11EdgeS004G013082P01AtanDown) * q11EdgeS004G013082P01AtanP6) / (13 : Rat))) = N3.frac (-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-121913147448388974258781238769629054822850147931565681649848305886426536736966166937972615398615927361473319992221882206016077197797629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (55846784588471035820123173887617387856493676026293745241740839506457444819987997294306061420491422874517533832310465408116144010066169043760271 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1915991372110928471640863660110219280723714594604879317139218375613633850690840091266623681407156838003063799961945491037483139765185499982532588860908336603007 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanH0) + (((-q11EdgeS004G013082P01AtanDown) * q11EdgeS004G013082P01AtanP6) / (13 : Rat))) = N3.frac (-1915991372110928471640863660110219280723714594604879317139218375613633850690840091266623681407156838003063799961945491037483139765185499982532588860908336603007) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-47808853095 : Int) * 1099511627776 - (-95617706191 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G013082P01AtanUp - q11EdgeS004G013082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1915991372110928471640863660110219280723714594604879317139218375613633850690840091266623681407156838003063799961945491037483139765185499982532588860908336603007 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanH0) + (((-q11EdgeS004G013082P01AtanDown) * q11EdgeS004G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P01AtanUp - q11EdgeS004G013082P01AtanDown)) = N3.frac (-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G013082P01AtanSeries.lo = N3.frac (-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62e08efc6b4c343f
  have hBridge53 : q11EdgeS004G013082P01AtanSeries.hi = N3.frac (-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f844979cc3418c04
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanH0) - (((-q11EdgeS004G013082P01AtanDown) * q11EdgeS004G013082P01AtanP6) / (13 : Rat))) = q11EdgeS004G013082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G013082P01AtanDown * q11EdgeS004G013082P01AtanH0) + (((-q11EdgeS004G013082P01AtanDown) * q11EdgeS004G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P01AtanUp - q11EdgeS004G013082P01AtanDown)) = q11EdgeS004G013082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_25fc9d1f9292c9ef : q11EdgeS004G013082P01AtanShifted.lo = N3.frac (793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10acfc8ca7674321 : q11EdgeS004G013082P01AtanShifted.hi = N3.frac (158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanShifted_exact : atanS q11EdgeS004G013082P01AtanReduced = q11EdgeS004G013082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P01AtanReduced q11EdgeS004G013082P01AtanRatio q11EdgeS004G013082P01AtanIndex q11EdgeS004G013082P01AtanSeries q11EdgeS004G013082P01AtanShifted
    q11EdgeS004G013082P01AtanIndex_exact q11EdgeS004G013082P01AtanRatio_exact q11EdgeS004G013082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P01AtanSeries.lo = N3.frac (-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62e08efc6b4c343f
  have hBridge9 : q11EdgeS004G013082P01AtanSeries.hi = N3.frac (-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f844979cc3418c04
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1915991372110983759957606246435681202665863335818857245878484406421423174121951484136995469524478201003870086470591263395977127125939534965102554368261659271297 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G013082P01AtanSeries.lo) = N3.frac (793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1915991372090840019719580250101278702549995569427387088091169286257855175655650824127318489641682668229850229127532004735716888146853292259036368744962359320447 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G013082P01AtanSeries.hi) = N3.frac (158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P01AtanShifted.lo = N3.frac (793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25fc9d1f9292c9ef
  have hBridge21 : q11EdgeS004G013082P01AtanShifted.hi = N3.frac (158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10acfc8ca7674321
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G013082P01AtanSeries.lo) = q11EdgeS004G013082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G013082P01AtanSeries.hi) = q11EdgeS004G013082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a477138c58963346 : q11EdgeS004G013082P01AtanPositive.lo = N3.frac (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34c9a1640aeecdb8 : q11EdgeS004G013082P01AtanPositive.hi = N3.frac (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P01AtanPositive_exact : atanP q11EdgeS004G013082P01AtanMagnitude = q11EdgeS004G013082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P01AtanMagnitude q11EdgeS004G013082P01AtanReduced q11EdgeS004G013082P01AtanShifted q11EdgeS004G013082P01AtanPositive
    q11EdgeS004G013082P01AtanReduced_exact q11EdgeS004G013082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P01AtanMagnitude = N3.frac (4926185362099177820087) (1949907228025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1949907228025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949907228024999999999 rfl
  have hInt7 : (1 : Int) * 1949907228025000000000 < (4926185362099177820087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2976278134074177820086 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P01AtanShifted.lo = N3.frac (793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25fc9d1f9292c9ef
  have hBridge24 : q11EdgeS004G013082P01AtanShifted.hi = N3.frac (158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10acfc8ca7674321
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (158783319840316525435697023809754317707574400628008102627505812711634929430174565618395425508371178916290670666537506995048994534508095041199172833989049575453039058817535933 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P01AtanShifted.hi) = N3.frac (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (793916599199661570406242240820977633986764402716941515977201197171591406296511547060406076413909280209035503507125297360527518729193657010004288392921132481498273589220634959 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P01AtanShifted.lo) = N3.frac (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P01AtanPositive.lo = N3.frac (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a477138c58963346
  have hBridge46 : q11EdgeS004G013082P01AtanPositive.hi = N3.frac (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34c9a1640aeecdb8
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P01AtanShifted.hi) = q11EdgeS004G013082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P01AtanShifted.lo) = q11EdgeS004G013082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P01AtanValue_exact : atanI q11EdgeS004G013082P01AtanArgument = q11EdgeS004G013082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P01AtanArgument q11EdgeS004G013082P01AtanMagnitude q11EdgeS004G013082P01AtanPositive q11EdgeS004G013082P01AtanValue
    q11EdgeS004G013082P01AtanMagnitude_exact q11EdgeS004G013082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P01AtanArgument = N3.frac (4926185362099177820087) (1949907228025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1949907228025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949907228024999999999 rfl
  have hInt7 : (0 : Int) * 1949907228025000000000 ≤ (4926185362099177820087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4926185362099177820087 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P01AtanPositive.lo = N3.frac (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a477138c58963346
  have hBridge10 : q11EdgeS004G013082P01AtanPositive.hi = N3.frac (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34c9a1640aeecdb8
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1312700640228 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 320948441351408155321790143090893185090583810411376834915971369794961697842318681132408297216391453165339249190433535999809040774040925558541979718269189622011596069475975168 rfl
  have hInt13 : (502970193829983386849244936986399923918980822627189799026430825193296989260816910170421887283054173983328667219115438559528983050055679113289506365399948828646530076386635843 : Int) * 1099511627776 < ((1312700640228 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 100336929884825303348907370890818825799698020914365603490528229279010721754962934081068563665952411859979867056783445139077220143414524527421401782483501577988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P01AtanPositive.lo) = N3.frac (1312700640228) 1099511627776 := root129_rdn_cert (1312700640228 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1312700640230 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1610539620854953125074731728920713114712191878304066385621666705906528290939334134530969772916755405273369265174862517842866843315098735168772458493240953800714298463119998975 rfl
  have hInt17 : (2514850969151837991028999697440699410612779151408590792564739038136211748118608321860529798033149524669398107443198027037995347099805638290911264126960245791148656624319041201 : Int) * 1099511627776 ≤ (1312700640230 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 495887235326214168278755840987846939739217278324645806410831289463333807047073941536414531494963919853226316061222387851564461272178515261044449010522502199285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G013082P01AtanPositive.hi) = N3.frac (1312700640230) 1099511627776 := root129_rup_cert (1312700640230 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P01AtanValue.lo = N3.frac (328175160057) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G013082P01AtanValue.hi = N3.frac (656350320115) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1312700640228 : Int) * 274877906944 = (328175160057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P01AtanPositive.lo) = q11EdgeS004G013082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1312700640230 : Int) * 549755813888 = (656350320115 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P01AtanPositive.hi) = q11EdgeS004G013082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P01 : EV := ⟨⟨((110528752601 : Rat) / 549755813888), ((110528752603 : Rat) / 549755813888)⟩, ⟨((176277717833 : Rat) / 274877906944), ((705110871333 : Rat) / 1099511627776)⟩, ⟨((328175160057 : Rat) / 274877906944), ((656350320115 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G013082P01AtU_exact : edge q11EdgeS004G013082P01U q11EdgeS004G013082Y = q11EdgeS004G013082P01 := by
  refine q11Edge082_exact q11EdgeS004G013082P01U q11EdgeS004G013082Y q11EdgeS004G013082P01LogArgument q11EdgeS004G013082P01AtanArgument q11EdgeS004G013082P01LogValue q11EdgeS004G013082P01AtanValue q11EdgeS004G013082P01
    q11EdgeS004G013082P01LogArgument_exact q11EdgeS004G013082P01AtanArgument_exact q11EdgeS004G013082P01LogValue_exact q11EdgeS004G013082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P01U = N3.frac (4926185362099177820087) (2790012638805830502500) := rfl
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
  have hInt17 : 0 < (2790012638805830502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2790012638805830502499 rfl
  have hInt18 : (0 : Int) * 2790012638805830502500 ≤ (4926185362099177820087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4926185362099177820087 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P01LogValue.lo = N3.frac (176277717833) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G013082P01LogValue.hi = N3.frac (705110871333) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176277717833 : Int) * (274877906944 : Int) = (176277717833 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.lo) = N3.frac (176277717833) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (705110871333 : Int) * (1099511627776 : Int) = (705110871333 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.hi) = N3.frac (705110871333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P01AtanValue.lo = N3.frac (328175160057) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G013082P01AtanValue.hi = N3.frac (656350320115) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176277717833 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-98600189111 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.lo) - (1 : Rat)) = N3.frac (-98600189111) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4926185362099177820087 : Int) * (-98600189111 : Int) * (766912834502252960150831759360000 : Int) = (-485722808298818944998194934472657 : Int) * 2790012638805830502500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.lo) - (1 : Rat))) = N3.frac (-485722808298818944998194934472657) (766912834502252960150831759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2396602607819540500471349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (328175160057 : Int) * (2396602607819540500471349248 : Int) = (1999722239541892409366953125 : Int) * 1116005055522332201 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P01AtanValue.lo) = N3.frac (1999722239541892409366953125) (2396602607819540500471349248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2396602607819540500471349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-485722808298818944998194934472657 : Int) * 2396602607819540500471349248 + (1999722239541892409366953125 : Int) * 766912834502252960150831759360000) * (766912834502252960150831759360000 : Int) = (154188308354586625999230065527343 : Int) * 766912834502252960150831759360000 * 2396602607819540500471349248 := rfl
  have hBridge57 : ((q11EdgeS004G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P01AtanValue.lo)) = N3.frac (154188308354586625999230065527343) (766912834502252960150831759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((705110871333 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-394400756443 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.hi) - (1 : Rat)) = N3.frac (-394400756443) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4926185362099177820087 : Int) * (-394400756443 : Int) * (3067651338009011840603327037440000 : Int) = (-1942891233190349594630680560070541 : Int) * 2790012638805830502500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1942891233190349594630680560070541) (3067651338009011840603327037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (656350320115 : Int) * (4793205215639081000942698496 : Int) = (3999444479089878278821484375 : Int) * 1116005055522332201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P01AtanValue.hi) = N3.frac (3999444479089878278821484375) (4793205215639081000942698496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1942891233190349594630680560070541 : Int) * 4793205215639081000942698496 + (3999444479089878278821484375 : Int) * 3067651338009011840603327037440000) * (3067651338009011840603327037440000 : Int) = (616753233427172503815069439929459 : Int) * 3067651338009011840603327037440000 * 4793205215639081000942698496 := rfl
  have hBridge77 : ((q11EdgeS004G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P01AtanValue.hi)) = N3.frac (616753233427172503815069439929459) (3067651338009011840603327037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (766912834502252960150831759360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (221057505202 : Int) * 766912834502252960150831759360000 ≤ (154188308354586625999230065527343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517012528750781521338033575559168 rfl
  have hInt80 : (154188308354586625999230065527343 : Int) * 1099511627776 < ((221057505202 : Int)+1) * 766912834502252960150831759360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249900305751471438812798183800831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P01AtanValue.lo))) = N3.frac (221057505202) 1099511627776 := root129_rdn_cert (221057505202 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3067651338009011840603327037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((221057505206 : Int)-1) * 3067651338009011840603327037440000 < (616753233427172503815069439929459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2569385527779973056102085829853183 rfl
  have hInt84 : (616753233427172503815069439929459 : Int) * 1099511627776 ≤ (221057505206 : Int) * 3067651338009011840603327037440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498265810229038784501241207586816 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P01AtanValue.hi))) = N3.frac (221057505206) 1099511627776 := root129_rup_cert (221057505206 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P01.g.lo = N3.frac (110528752601) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (221057505202 : Int) * 549755813888 = (110528752601 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P01AtanValue.lo))) = q11EdgeS004G013082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P01.g.hi = N3.frac (110528752603) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (221057505206 : Int) * 549755813888 = (110528752603 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P01AtanValue.hi))) = q11EdgeS004G013082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P01.l.lo = N3.frac (176277717833) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176277717833 : Int) * 274877906944 = (176277717833 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.lo) = q11EdgeS004G013082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P01.l.hi = N3.frac (705110871333) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (705110871333 : Int) * 1099511627776 = (705110871333 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P01LogValue.hi) = q11EdgeS004G013082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P01.a.lo = N3.frac (328175160057) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (328175160057 : Int) * 274877906944 = (328175160057 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G013082P01AtanValue.lo = q11EdgeS004G013082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P01.a.hi = N3.frac (656350320115) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (656350320115 : Int) * 549755813888 = (656350320115 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G013082P01AtanValue.hi = q11EdgeS004G013082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P01_exact : edge (q11EdgeS004G013082X - pinnedEdge 1) q11EdgeS004G013082Y = q11EdgeS004G013082P01 := by
  rw [q11EdgeS004G013082P01U_exact]
  exact q11EdgeS004G013082P01AtU_exact

end Li2Lean.P0.Q11Data
end
