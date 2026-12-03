/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082F02U : Rat := ((6140200276690342973429 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082F02LogArgument : Rat := ((37722145706376030815669011353770793000018041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082F02AtanArgument : Rat := ((6140200276690342973429 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082F02U_exact : q11EdgeS001G024082X + frequencyEdge 2 = q11EdgeS001G024082F02U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 2 + (5 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (6140200276690342973429 : Int) * 1253064208311491605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G024082X + frequencyEdge 2) = N3.frac (6140200276690342973429) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082F02U = N3.frac (6140200276690342973429) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6140200276690342973429 : Int) * 1253064208311491605000 = (6140200276690342973429 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X + frequencyEdge 2) = q11EdgeS001G024082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082F02LogArgument_exact : q11EdgeS001G024082F02U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082F02LogArgument := by
  have hBridge1 : q11EdgeS001G024082F02U = N3.frac (6140200276690342973429) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6140200276690342973429 : Int) * (6140200276690342973429 : Int) * (1570169910151305226732974699985476025000000 : Int) = (37702059437868164408443386353770793000018041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082F02U * q11EdgeS001G024082F02U) = N3.frac (37702059437868164408443386353770793000018041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02U ^ 2) = (q11EdgeS001G024082F02U * q11EdgeS001G024082F02U) := pow_two q11EdgeS001G024082F02U
  have hBridge8 : (q11EdgeS001G024082F02U ^ 2) = N3.frac (37702059437868164408443386353770793000018041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37702059437868164408443386353770793000018041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (37722145706376030815669011353770793000018041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082F02U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (37722145706376030815669011353770793000018041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082F02LogArgument = N3.frac (37722145706376030815669011353770793000018041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37722145706376030815669011353770793000018041 : Int) * 1570169910151305226732974699985476025000000 = (37722145706376030815669011353770793000018041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082F02U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082F02AtanArgument_exact : q11EdgeS001G024082F02U / q11EdgeS001G024082Y = q11EdgeS001G024082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G024082F02U = N3.frac (6140200276690342973429) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6140200276690342973429 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (6140200276690342973429 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082F02U / q11EdgeS001G024082Y) = N3.frac (6140200276690342973429) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082F02AtanArgument = N3.frac (6140200276690342973429) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6140200276690342973429 : Int) * 141726033275000000000 = (6140200276690342973429 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082F02U / q11EdgeS001G024082Y) = q11EdgeS001G024082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082F02LogK : Int := 5
def q11EdgeS001G024082F02LogDown : Rat := ((412733376423 : Rat) / 549755813888)
def q11EdgeS001G024082F02LogUp : Rat := ((825466752847 : Rat) / 1099511627776)
def q11EdgeS001G024082F02LogY : Rat := ((-137022437465 : Rat) / 962489190311)
theorem q11EdgeS001G024082F02LogK_exact : logRed q11EdgeS001G024082F02LogArgument = q11EdgeS001G024082F02LogK := by
  have hBridge1 : q11EdgeS001G024082F02LogArgument = N3.frac (37722145706376030815669011353770793000018041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22048954461660794239624146151561601880439 : Int) * 37722145706376030815669011353770793000018041 + (529709471248159726698525107445436744815621 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082F02LogArgument.num = (37722145706376030815669011353770793000018041 : Int) ∧ q11EdgeS001G024082F02LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (-22048954461660794239624146151561601880439) (529709471248159726698525107445436744815621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37722145706376030815669011353770793000018041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37722145706376030815669011353770793000018041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37722145706376030815669011353770793000018041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25122718562420883627727595199767616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37722145706376030815669011353770793000018041 : Int) * 1 * (25122718562420883627727595199767616400000000 : Int) = (37722145706376030815669011353770793000018041 : Int) * 1570169910151305226732974699985476025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082F02LogArgument / pow2z (4 : Int)) = N3.frac (37722145706376030815669011353770793000018041) (25122718562420883627727595199767616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25122718562420883627727595199767616400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25122718562420883627727595199767616399999999 rfl
  have hInt41 : (4 : Int) * 25122718562420883627727595199767616400000000 < (37722145706376030815669011353770793000018041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12675562869444557936096653262241913400054122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G024082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G024082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37722145706376030815669011353770793000018041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G024082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G024082F02LogDown_exact : rdn (q11EdgeS001G024082F02LogArgument / pow2z q11EdgeS001G024082F02LogK) = q11EdgeS001G024082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogArgument = N3.frac (37722145706376030815669011353770793000018041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50245437124841767255455190399535232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37722145706376030815669011353770793000018041 : Int) * 1 * (50245437124841767255455190399535232800000000 : Int) = (37722145706376030815669011353770793000018041 : Int) * 1570169910151305226732974699985476025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F02LogArgument / pow2z q11EdgeS001G024082F02LogK) = N3.frac (37722145706376030815669011353770793000018041) (50245437124841767255455190399535232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50245437124841767255455190399535232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825466752846 : Int) * 50245437124841767255455190399535232800000000 ≤ (37722145706376030815669011353770793000018041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49967046169486281264128000069510108476706816 rfl
  have hInt18 : (37722145706376030815669011353770793000018041 : Int) * 1099511627776 < ((825466752846 : Int)+1) * 50245437124841767255455190399535232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278390955355485991327190330025124323293183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082F02LogArgument / pow2z q11EdgeS001G024082F02LogK)) = N3.frac (825466752846) 1099511627776 := root129_rdn_cert (825466752846 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F02LogDown = N3.frac (412733376423) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825466752846 : Int) * 549755813888 = (412733376423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082F02LogArgument / pow2z q11EdgeS001G024082F02LogK)) = q11EdgeS001G024082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F02LogUp_exact : rup (q11EdgeS001G024082F02LogArgument / pow2z q11EdgeS001G024082F02LogK) = q11EdgeS001G024082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogArgument = N3.frac (37722145706376030815669011353770793000018041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50245437124841767255455190399535232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37722145706376030815669011353770793000018041 : Int) * 1 * (50245437124841767255455190399535232800000000 : Int) = (37722145706376030815669011353770793000018041 : Int) * 1570169910151305226732974699985476025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F02LogArgument / pow2z q11EdgeS001G024082F02LogK) = N3.frac (37722145706376030815669011353770793000018041) (50245437124841767255455190399535232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50245437124841767255455190399535232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825466752847 : Int)-1) * 50245437124841767255455190399535232800000000 < (37722145706376030815669011353770793000018041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49967046169486281264128000069510108476706815 rfl
  have hInt18 : (37722145706376030815669011353770793000018041 : Int) * 1099511627776 ≤ (825466752847 : Int) * 50245437124841767255455190399535232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278390955355485991327190330025124323293184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082F02LogArgument / pow2z q11EdgeS001G024082F02LogK)) = N3.frac (825466752847) 1099511627776 := root129_rup_cert (825466752847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F02LogUp = N3.frac (825466752847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825466752847 : Int) * 1099511627776 = (825466752847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082F02LogArgument / pow2z q11EdgeS001G024082F02LogK)) = q11EdgeS001G024082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F02LogY_exact : logCoordinate q11EdgeS001G024082F02LogDown = q11EdgeS001G024082F02LogY := by
  have hBridge1 : q11EdgeS001G024082F02LogDown = N3.frac (412733376423) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((412733376423 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137022437465 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082F02LogDown - (1 : Rat)) = N3.frac (-137022437465) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((412733376423 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962489190311 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082F02LogDown + (1 : Rat)) = N3.frac (962489190311) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137022437465 : Int) * 549755813888 * (962489190311 : Int) = (-137022437465 : Int) * 549755813888 * (962489190311 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082F02LogDown - (1 : Rat)) / (q11EdgeS001G024082F02LogDown + (1 : Rat))) = N3.frac (-137022437465) (962489190311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082F02LogDown = ((q11EdgeS001G024082F02LogDown - (1 : Rat)) / (q11EdgeS001G024082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082F02LogDown = N3.frac (-137022437465) (962489190311) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt23 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137022437465 : Int) * 962489190311 = (-137022437465 : Int) * 962489190311 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082F02LogDown = q11EdgeS001G024082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082F02LogH0 : Rat := ((476049262598700360315539727499024283755875596831053992290954742389509992926582035591452805123920475516689104049275063009468 : Rat) / 472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493)
def q11EdgeS001G024082F02LogH1 : Rat := ((172228446779927851314936854083799535904268347314973756749914946495825849067563880963821801576465671 : Rat) / 510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733)
def q11EdgeS001G024082F02LogH2 : Rat := ((559048761482457096665258378515741805226627236632807986705376437141749278048 : Rat) / 2754725967341450324502637287860678626361965689669762719207799878042166395865)
def q11EdgeS001G024082F02LogH3 : Rat := ((86322279376623171971675267069336720582905267794959 : Rat) / 594725660408377221877299199385006217620685192705813)
def q11EdgeS001G024082F02LogH4 : Rat := ((10359216191440416659679956 : Rat) / 91712158705086913251395379)
def q11EdgeS001G024082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F02LogP1 : Rat := ((18775148368849835626225 : Rat) / 926385441465524376276721)
def q11EdgeS001G024082F02LogP2 : Rat := ((352506196272324643366295354093201237907750625 : Rat) / 858189986159274490443433188145752117778766511841)
def q11EdgeS001G024082F02LogP3 : Rat := ((6618356135951796035522166017540644746103387672552008461178010140625 : Rat) / 795014709189451753103214224490816342384405682444375965139336184139153361)
def q11EdgeS001G024082F02LogP4 : Rat := ((124260618410382664294379531152314747880855861581781188646305689803729632099057447187890625 : Rat) / 736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281)
def q11EdgeS001G024082F02LogP5 : Rat := ((2333011547059967934244005041439485374702231687644043115362101336651766698344992013143462204194420894533681640625 : Rat) / 682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601)
def q11EdgeS001G024082F02LogP6 : Rat := ((43802637942290788487839526474592999849944255885079741701486406615722687417814088793384125911532961845775337478569287266415332275390625 : Rat) / 632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321)
theorem q11EdgeS001G024082F02LogH6_exact : hsum (q11EdgeS001G024082F02LogY ^ 2) 6 0 = q11EdgeS001G024082F02LogH6 := by
  have hBridge1 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt2 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge6 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge8 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082F02LogH5_exact : hsum (q11EdgeS001G024082F02LogY ^ 2) 5 1 = q11EdgeS001G024082F02LogH5 := by
  have hBridge1 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt2 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge6 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge8 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18775148368849835626225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 926385441465524376276721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH6)) = q11EdgeS001G024082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 5 0 q11EdgeS001G024082F02LogH6 q11EdgeS001G024082F02LogH5 q11EdgeS001G024082F02LogH6_exact hBridge32
theorem q11EdgeS001G024082F02LogH4_exact : hsum (q11EdgeS001G024082F02LogY ^ 2) 4 2 = q11EdgeS001G024082F02LogH4 := by
  have hBridge1 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt2 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge6 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge8 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogH4 = N3.frac (10359216191440416659679956) (91712158705086913251395379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10190239856120768139043931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18775148368849835626225 : Int) * (1 : Int) * (10190239856120768139043931 : Int) = (18775148368849835626225 : Int) * 926385441465524376276721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH5) = N3.frac (18775148368849835626225) (10190239856120768139043931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10190239856120768139043931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91712158705086913251395379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10190239856120768139043931 + (18775148368849835626225 : Int) * 9) * (91712158705086913251395379 : Int) = (10359216191440416659679956 : Int) * 9 * 10190239856120768139043931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH5)) = N3.frac (10359216191440416659679956) (91712158705086913251395379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91712158705086913251395379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91712158705086913251395379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10359216191440416659679956 : Int) * 91712158705086913251395379 = (10359216191440416659679956 : Int) * 91712158705086913251395379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH5)) = q11EdgeS001G024082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 4 1 q11EdgeS001G024082F02LogH5 q11EdgeS001G024082F02LogH4 q11EdgeS001G024082F02LogH5_exact hBridge32
theorem q11EdgeS001G024082F02LogH3_exact : hsum (q11EdgeS001G024082F02LogY ^ 2) 3 3 = q11EdgeS001G024082F02LogH3 := by
  have hBridge1 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt2 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge6 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge8 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogH3 = N3.frac (86322279376623171971675267069336720582905267794959) (594725660408377221877299199385006217620685192705813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F02LogH4 = N3.frac (10359216191440416659679956) (91712158705086913251395379) := rfl
  have hInt19 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91712158705086913251395379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84960808629768174553899885626429459660097884672259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18775148368849835626225 : Int) * (10359216191440416659679956 : Int) * (84960808629768174553899885626429459660097884672259 : Int) = (194495820979285345396483063272465846115340446100 : Int) * 926385441465524376276721 * 91712158705086913251395379 := rfl
  have hBridge23 : ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH4) = N3.frac (194495820979285345396483063272465846115340446100) (84960808629768174553899885626429459660097884672259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84960808629768174553899885626429459660097884672259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (594725660408377221877299199385006217620685192705813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84960808629768174553899885626429459660097884672259 + (194495820979285345396483063272465846115340446100 : Int) * 7) * (594725660408377221877299199385006217620685192705813 : Int) = (86322279376623171971675267069336720582905267794959 : Int) * 7 * 84960808629768174553899885626429459660097884672259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH4)) = N3.frac (86322279376623171971675267069336720582905267794959) (594725660408377221877299199385006217620685192705813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (594725660408377221877299199385006217620685192705813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (594725660408377221877299199385006217620685192705813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86322279376623171971675267069336720582905267794959 : Int) * 594725660408377221877299199385006217620685192705813 = (86322279376623171971675267069336720582905267794959 : Int) * 594725660408377221877299199385006217620685192705813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH4)) = q11EdgeS001G024082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 3 2 q11EdgeS001G024082F02LogH4 q11EdgeS001G024082F02LogH3 q11EdgeS001G024082F02LogH4_exact hBridge32
theorem q11EdgeS001G024082F02LogH2_exact : hsum (q11EdgeS001G024082F02LogY ^ 2) 2 4 = q11EdgeS001G024082F02LogH2 := by
  have hBridge1 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt2 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge6 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge8 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogH2 = N3.frac (559048761482457096665258378515741805226627236632807986705376437141749278048) (2754725967341450324502637287860678626361965689669762719207799878042166395865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F02LogH3 = N3.frac (86322279376623171971675267069336720582905267794959) (594725660408377221877299199385006217620685192705813) := rfl
  have hInt19 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (594725660408377221877299199385006217620685192705813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (550945193468290064900527457572135725272393137933952543841559975608433279173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18775148368849835626225 : Int) * (86322279376623171971675267069336720582905267794959 : Int) * (550945193468290064900527457572135725272393137933952543841559975608433279173 : Int) = (1620713602833406352946184188721215990846819739771088572763292306663199775 : Int) * 926385441465524376276721 * 594725660408377221877299199385006217620685192705813 := rfl
  have hBridge23 : ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH3) = N3.frac (1620713602833406352946184188721215990846819739771088572763292306663199775) (550945193468290064900527457572135725272393137933952543841559975608433279173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (550945193468290064900527457572135725272393137933952543841559975608433279173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2754725967341450324502637287860678626361965689669762719207799878042166395865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 550945193468290064900527457572135725272393137933952543841559975608433279173 + (1620713602833406352946184188721215990846819739771088572763292306663199775 : Int) * 5) * (2754725967341450324502637287860678626361965689669762719207799878042166395865 : Int) = (559048761482457096665258378515741805226627236632807986705376437141749278048 : Int) * 5 * 550945193468290064900527457572135725272393137933952543841559975608433279173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH3)) = N3.frac (559048761482457096665258378515741805226627236632807986705376437141749278048) (2754725967341450324502637287860678626361965689669762719207799878042166395865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2754725967341450324502637287860678626361965689669762719207799878042166395865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2754725967341450324502637287860678626361965689669762719207799878042166395865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (559048761482457096665258378515741805226627236632807986705376437141749278048 : Int) * 2754725967341450324502637287860678626361965689669762719207799878042166395865 = (559048761482457096665258378515741805226627236632807986705376437141749278048 : Int) * 2754725967341450324502637287860678626361965689669762719207799878042166395865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH3)) = q11EdgeS001G024082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 2 3 q11EdgeS001G024082F02LogH3 q11EdgeS001G024082F02LogH2 q11EdgeS001G024082F02LogH3_exact hBridge32
theorem q11EdgeS001G024082F02LogH1_exact : hsum (q11EdgeS001G024082F02LogY ^ 2) 1 5 = q11EdgeS001G024082F02LogH1 := by
  have hBridge1 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt2 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge6 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge8 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogH1 = N3.frac (172228446779927851314936854083799535904268347314973756749914946495825849067563880963821801576465671) (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F02LogH2 = N3.frac (559048761482457096665258378515741805226627236632807986705376437141749278048) (2754725967341450324502637287860678626361965689669762719207799878042166395865) := rfl
  have hInt19 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2754725967341450324502637287860678626361965689669762719207799878042166395865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18775148368849835626225 : Int) * (559048761482457096665258378515741805226627236632807986705376437141749278048 : Int) * (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 : Int) = (2099244688450975034677899734756874246003487551015199484507459549277902720288160654493172745121760 : Int) * 926385441465524376276721 * 2754725967341450324502637287860678626361965689669762719207799878042166395865 := rfl
  have hBridge23 : ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH2) = N3.frac (2099244688450975034677899734756874246003487551015199484507459549277902720288160654493172745121760) (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 + (2099244688450975034677899734756874246003487551015199484507459549277902720288160654493172745121760 : Int) * 3) * (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 : Int) = (172228446779927851314936854083799535904268347314973756749914946495825849067563880963821801576465671 : Int) * 3 * 510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH2)) = N3.frac (172228446779927851314936854083799535904268347314973756749914946495825849067563880963821801576465671) (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172228446779927851314936854083799535904268347314973756749914946495825849067563880963821801576465671 : Int) * 510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 = (172228446779927851314936854083799535904268347314973756749914946495825849067563880963821801576465671 : Int) * 510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH2)) = q11EdgeS001G024082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 1 4 q11EdgeS001G024082F02LogH2 q11EdgeS001G024082F02LogH1 q11EdgeS001G024082F02LogH2_exact hBridge32
theorem q11EdgeS001G024082F02LogH0_exact : hsum (q11EdgeS001G024082F02LogY ^ 2) 0 6 = q11EdgeS001G024082F02LogH0 := by
  have hBridge1 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt2 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge6 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge8 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F02LogH0 = N3.frac (476049262598700360315539727499024283755875596831053992290954742389509992926582035591452805123920475516689104049275063009468) (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F02LogH1 = N3.frac (172228446779927851314936854083799535904268347314973756749914946495825849067563880963821801576465671) (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733) := rfl
  have hInt19 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18775148368849835626225 : Int) * (172228446779927851314936854083799535904268347314973756749914946495825849067563880963821801576465671 : Int) * (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 : Int) = (3233614641629703122696362400257051042858818492547354973596861111726916798203853851204520648025280127395718323736499821975 : Int) * 926385441465524376276721 * 510387606274430628840776863047127984974794579291875671796222460839643839041827160927985886494031733 := rfl
  have hBridge23 : ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH1) = N3.frac (3233614641629703122696362400257051042858818492547354973596861111726916798203853851204520648025280127395718323736499821975) (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 + (3233614641629703122696362400257051042858818492547354973596861111726916798203853851204520648025280127395718323736499821975 : Int) * 1) * (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 : Int) = (476049262598700360315539727499024283755875596831053992290954742389509992926582035591452805123920475516689104049275063009468 : Int) * 1 * 472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH1)) = N3.frac (476049262598700360315539727499024283755875596831053992290954742389509992926582035591452805123920475516689104049275063009468) (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (476049262598700360315539727499024283755875596831053992290954742389509992926582035591452805123920475516689104049275063009468 : Int) * 472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 = (476049262598700360315539727499024283755875596831053992290954742389509992926582035591452805123920475516689104049275063009468 : Int) * 472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F02LogY ^ 2) * q11EdgeS001G024082F02LogH1)) = q11EdgeS001G024082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 0 5 q11EdgeS001G024082F02LogH1 q11EdgeS001G024082F02LogH0 q11EdgeS001G024082F02LogH1_exact hBridge32
theorem q11EdgeS001G024082F02LogP0_exact : (q11EdgeS001G024082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F02LogP0 := by
  have hBridge1 : q11EdgeS001G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082F02LogP1_exact : (q11EdgeS001G024082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F02LogP1 := by
  have hBridge1 : q11EdgeS001G024082F02LogP1 = N3.frac (18775148368849835626225) (926385441465524376276721) := rfl
  have hBridge2 : q11EdgeS001G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt4 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge8 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge10 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18775148368849835626225 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 1 * 926385441465524376276721 := rfl
  have hBridge15 : (q11EdgeS001G024082F02LogP0 * (q11EdgeS001G024082F02LogY ^ 2)) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18775148368849835626225 : Int) * 926385441465524376276721 = (18775148368849835626225 : Int) * 926385441465524376276721 := rfl
  have hBridge19 : (q11EdgeS001G024082F02LogP0 * (q11EdgeS001G024082F02LogY ^ 2)) = q11EdgeS001G024082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 0 q11EdgeS001G024082F02LogP0 q11EdgeS001G024082F02LogP1 q11EdgeS001G024082F02LogP0_exact hBridge19
theorem q11EdgeS001G024082F02LogP2_exact : (q11EdgeS001G024082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F02LogP2 := by
  have hBridge1 : q11EdgeS001G024082F02LogP2 = N3.frac (352506196272324643366295354093201237907750625) (858189986159274490443433188145752117778766511841) := rfl
  have hBridge2 : q11EdgeS001G024082F02LogP1 = N3.frac (18775148368849835626225) (926385441465524376276721) := rfl
  have hBridge3 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt4 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge8 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge10 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge9.trans hBridge8
  have hInt11 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858189986159274490443433188145752117778766511841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18775148368849835626225 : Int) * (18775148368849835626225 : Int) * (858189986159274490443433188145752117778766511841 : Int) = (352506196272324643366295354093201237907750625 : Int) * 926385441465524376276721 * 926385441465524376276721 := rfl
  have hBridge15 : (q11EdgeS001G024082F02LogP1 * (q11EdgeS001G024082F02LogY ^ 2)) = N3.frac (352506196272324643366295354093201237907750625) (858189986159274490443433188145752117778766511841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858189986159274490443433188145752117778766511841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858189986159274490443433188145752117778766511841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352506196272324643366295354093201237907750625 : Int) * 858189986159274490443433188145752117778766511841 = (352506196272324643366295354093201237907750625 : Int) * 858189986159274490443433188145752117778766511841 := rfl
  have hBridge19 : (q11EdgeS001G024082F02LogP1 * (q11EdgeS001G024082F02LogY ^ 2)) = q11EdgeS001G024082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 1 q11EdgeS001G024082F02LogP1 q11EdgeS001G024082F02LogP2 q11EdgeS001G024082F02LogP1_exact hBridge19
theorem q11EdgeS001G024082F02LogP3_exact : (q11EdgeS001G024082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F02LogP3 := by
  have hBridge1 : q11EdgeS001G024082F02LogP3 = N3.frac (6618356135951796035522166017540644746103387672552008461178010140625) (795014709189451753103214224490816342384405682444375965139336184139153361) := rfl
  have hBridge2 : q11EdgeS001G024082F02LogP2 = N3.frac (352506196272324643366295354093201237907750625) (858189986159274490443433188145752117778766511841) := rfl
  have hBridge3 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt4 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge8 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge10 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge9.trans hBridge8
  have hInt11 : (858189986159274490443433188145752117778766511841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795014709189451753103214224490816342384405682444375965139336184139153361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (352506196272324643366295354093201237907750625 : Int) * (18775148368849835626225 : Int) * (795014709189451753103214224490816342384405682444375965139336184139153361 : Int) = (6618356135951796035522166017540644746103387672552008461178010140625 : Int) * 858189986159274490443433188145752117778766511841 * 926385441465524376276721 := rfl
  have hBridge15 : (q11EdgeS001G024082F02LogP2 * (q11EdgeS001G024082F02LogY ^ 2)) = N3.frac (6618356135951796035522166017540644746103387672552008461178010140625) (795014709189451753103214224490816342384405682444375965139336184139153361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (795014709189451753103214224490816342384405682444375965139336184139153361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (795014709189451753103214224490816342384405682444375965139336184139153361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6618356135951796035522166017540644746103387672552008461178010140625 : Int) * 795014709189451753103214224490816342384405682444375965139336184139153361 = (6618356135951796035522166017540644746103387672552008461178010140625 : Int) * 795014709189451753103214224490816342384405682444375965139336184139153361 := rfl
  have hBridge19 : (q11EdgeS001G024082F02LogP2 * (q11EdgeS001G024082F02LogY ^ 2)) = q11EdgeS001G024082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 2 q11EdgeS001G024082F02LogP2 q11EdgeS001G024082F02LogP3 q11EdgeS001G024082F02LogP2_exact hBridge19
theorem q11EdgeS001G024082F02LogP4_exact : (q11EdgeS001G024082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F02LogP4 := by
  have hBridge1 : q11EdgeS001G024082F02LogP4 = N3.frac (124260618410382664294379531152314747880855861581781188646305689803729632099057447187890625) (736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281) := rfl
  have hBridge2 : q11EdgeS001G024082F02LogP3 = N3.frac (6618356135951796035522166017540644746103387672552008461178010140625) (795014709189451753103214224490816342384405682444375965139336184139153361) := rfl
  have hBridge3 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt4 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge8 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge10 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge9.trans hBridge8
  have hInt11 : (795014709189451753103214224490816342384405682444375965139336184139153361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6618356135951796035522166017540644746103387672552008461178010140625 : Int) * (18775148368849835626225 : Int) * (736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281 : Int) = (124260618410382664294379531152314747880855861581781188646305689803729632099057447187890625 : Int) * 795014709189451753103214224490816342384405682444375965139336184139153361 * 926385441465524376276721 := rfl
  have hBridge15 : (q11EdgeS001G024082F02LogP3 * (q11EdgeS001G024082F02LogY ^ 2)) = N3.frac (124260618410382664294379531152314747880855861581781188646305689803729632099057447187890625) (736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124260618410382664294379531152314747880855861581781188646305689803729632099057447187890625 : Int) * 736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281 = (124260618410382664294379531152314747880855861581781188646305689803729632099057447187890625 : Int) * 736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281 := rfl
  have hBridge19 : (q11EdgeS001G024082F02LogP3 * (q11EdgeS001G024082F02LogY ^ 2)) = q11EdgeS001G024082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 3 q11EdgeS001G024082F02LogP3 q11EdgeS001G024082F02LogP4 q11EdgeS001G024082F02LogP3_exact hBridge19
theorem q11EdgeS001G024082F02LogP5_exact : (q11EdgeS001G024082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F02LogP5 := by
  have hBridge1 : q11EdgeS001G024082F02LogP5 = N3.frac (2333011547059967934244005041439485374702231687644043115362101336651766698344992013143462204194420894533681640625) (682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601) := rfl
  have hBridge2 : q11EdgeS001G024082F02LogP4 = N3.frac (124260618410382664294379531152314747880855861581781188646305689803729632099057447187890625) (736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281) := rfl
  have hBridge3 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt4 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge8 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge10 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge9.trans hBridge8
  have hInt11 : (736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124260618410382664294379531152314747880855861581781188646305689803729632099057447187890625 : Int) * (18775148368849835626225 : Int) * (682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601 : Int) = (2333011547059967934244005041439485374702231687644043115362101336651766698344992013143462204194420894533681640625 : Int) * 736490052344055741472982486359492041810670388588565182967131978123584183321539914758998393209281 * 926385441465524376276721 := rfl
  have hBridge15 : (q11EdgeS001G024082F02LogP4 * (q11EdgeS001G024082F02LogY ^ 2)) = N3.frac (2333011547059967934244005041439485374702231687644043115362101336651766698344992013143462204194420894533681640625) (682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2333011547059967934244005041439485374702231687644043115362101336651766698344992013143462204194420894533681640625 : Int) * 682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601 = (2333011547059967934244005041439485374702231687644043115362101336651766698344992013143462204194420894533681640625 : Int) * 682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601 := rfl
  have hBridge19 : (q11EdgeS001G024082F02LogP4 * (q11EdgeS001G024082F02LogY ^ 2)) = q11EdgeS001G024082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 4 q11EdgeS001G024082F02LogP4 q11EdgeS001G024082F02LogP5 q11EdgeS001G024082F02LogP4_exact hBridge19
theorem q11EdgeS001G024082F02LogP6_exact : (q11EdgeS001G024082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F02LogP6 := by
  have hBridge1 : q11EdgeS001G024082F02LogP6 = N3.frac (43802637942290788487839526474592999849944255885079741701486406615722687417814088793384125911532961845775337478569287266415332275390625) (632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321) := rfl
  have hBridge2 : q11EdgeS001G024082F02LogP5 = N3.frac (2333011547059967934244005041439485374702231687644043115362101336651766698344992013143462204194420894533681640625) (682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601) := rfl
  have hBridge3 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hInt4 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge8 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge10 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge9.trans hBridge8
  have hInt11 : (682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2333011547059967934244005041439485374702231687644043115362101336651766698344992013143462204194420894533681640625 : Int) * (18775148368849835626225 : Int) * (632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321 : Int) = (43802637942290788487839526474592999849944255885079741701486406615722687417814088793384125911532961845775337478569287266415332275390625 : Int) * 682273662275715234044507020344541461346344557487022564671512094195935174788424504675682950181666948613698969300921447601 * 926385441465524376276721 := rfl
  have hBridge15 : (q11EdgeS001G024082F02LogP5 * (q11EdgeS001G024082F02LogY ^ 2)) = N3.frac (43802637942290788487839526474592999849944255885079741701486406615722687417814088793384125911532961845775337478569287266415332275390625) (632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43802637942290788487839526474592999849944255885079741701486406615722687417814088793384125911532961845775337478569287266415332275390625 : Int) * 632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321 = (43802637942290788487839526474592999849944255885079741701486406615722687417814088793384125911532961845775337478569287266415332275390625 : Int) * 632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321 := rfl
  have hBridge19 : (q11EdgeS001G024082F02LogP5 * (q11EdgeS001G024082F02LogY ^ 2)) = q11EdgeS001G024082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02LogY ^ 2) 5 q11EdgeS001G024082F02LogP5 q11EdgeS001G024082F02LogP6 q11EdgeS001G024082F02LogP5_exact hBridge19
def q11EdgeS001G024082F02LogPositive : QI := ⟨((109231790277 : Rat) / 34359738368), ((1747708644455 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082F02LogPositive_exact : logPos q11EdgeS001G024082F02LogArgument q11EdgeS001G024082F02LogK = q11EdgeS001G024082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082F02LogArgument q11EdgeS001G024082F02LogK q11EdgeS001G024082F02LogDown q11EdgeS001G024082F02LogUp q11EdgeS001G024082F02LogY q11EdgeS001G024082F02LogH0 q11EdgeS001G024082F02LogP6 q11EdgeS001G024082F02LogPositive
    q11EdgeS001G024082F02LogDown_exact q11EdgeS001G024082F02LogUp_exact q11EdgeS001G024082F02LogY_exact q11EdgeS001G024082F02LogH0_exact q11EdgeS001G024082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F02LogDown = N3.frac (412733376423) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082F02LogUp = N3.frac (825466752847) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082F02LogY = N3.frac (-137022437465) (962489190311) := rfl
  have hBridge7 : q11EdgeS001G024082F02LogH0 = N3.frac (476049262598700360315539727499024283755875596831053992290954742389509992926582035591452805123920475516689104049275063009468) (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493) := rfl
  have hBridge8 : q11EdgeS001G024082F02LogP6 = N3.frac (43802637942290788487839526474592999849944255885079741701486406615722687417814088793384125911532961845775337478569287266415332275390625) (632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (412733376423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412733376422 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962489190311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962489190310 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137022437465 : Int) * 1 < (0 : Int) * 962489190311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137022437464 rfl
  have hBridge16 : q11EdgeS001G024082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082F02LogY) = N3.frac (137022437465) (962489190311) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137022437465) (962489190311))
  have hInt18 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137022437465 : Int) * (476049262598700360315539727499024283755875596831053992290954742389509992926582035591452805123920475516689104049275063009468 : Int) * (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 : Int) = (-65229430314689783511609009978958195769455879293102647828725938274211817677775179308022246278591224932118596323438670599798763732918620 : Int) * 962489190311 * 472815647957070657192843365098767232713016778338506637317357881277783076128378181740248284475895195389293385725538563187493 := rfl
  have hBridge22 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0) = N3.frac (-65229430314689783511609009978958195769455879293102647828725938274211817677775179308022246278591224932118596323438670599798763732918620) (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65229430314689783511609009978958195769455879293102647828725938274211817677775179308022246278591224932118596323438670599798763732918620 : Int) * (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 : Int) = (-130458860629379567023218019957916391538911758586205295657451876548423635355550358616044492557182449864237192646877341199597527465837240 : Int) * 1 * 455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) = N3.frac (-130458860629379567023218019957916391538911758586205295657451876548423635355550358616044492557182449864237192646877341199597527465837240) (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (608339741037548603827856140300535279379554658329261657301920319064641365804899742374904001151421668150986363458602062320455375885583600426603991474202445831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137022437465 : Int) * (43802637942290788487839526474592999849944255885079741701486406615722687417814088793384125911532961845775337478569287266415332275390625 : Int) * (608339741037548603827856140300535279379554658329261657301920319064641365804899742374904001151421668150986363458602062320455375885583600426603991474202445831 : Int) = (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625 : Int) * 962489190311 * 632048387827588541761675374050335295765659852601712278080533871327526631049268158657014738845108571422145112867516914365196782644392505877596321 := rfl
  have hBridge32 : ((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) = N3.frac (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625) (608339741037548603827856140300535279379554658329261657301920319064641365804899742374904001151421668150986363458602062320455375885583600426603991474202445831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962489190311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137022437465 : Int) * (-137022437465 : Int) * (926385441465524376276721 : Int) = (18775148368849835626225 : Int) * 962489190311 * 962489190311 := rfl
  have hBridge37 : (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) = N3.frac (18775148368849835626225) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082F02LogY ^ 2) = (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogY) := pow_two q11EdgeS001G024082F02LogY
  have hBridge39 : (q11EdgeS001G024082F02LogY ^ 2) = N3.frac (18775148368849835626225) (926385441465524376276721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 926385441465524376276721 - (18775148368849835626225 : Int) * 1) * (926385441465524376276721 : Int) = (907610293096674540650496 : Int) * 1 * 926385441465524376276721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2)) = N3.frac (907610293096674540650496) (926385441465524376276721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (608339741037548603827856140300535279379554658329261657301920319064641365804899742374904001151421668150986363458602062320455375885583600426603991474202445831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (926385441465524376276721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (596010457366403258194436634438060975734514088814752333987356115506839217234829371862077930397597393853780555230713930437218847632878255132687731381665529856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (907610293096674540650496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625 : Int) * 926385441465524376276721 * (596010457366403258194436634438060975734514088814752333987356115506839217234829371862077930397597393853780555230713930437218847632878255132687731381665529856 : Int) = (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625 : Int) * 608339741037548603827856140300535279379554658329261657301920319064641365804899742374904001151421668150986363458602062320455375885583600426603991474202445831 * (907610293096674540650496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))) = N3.frac (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625) (596010457366403258194436634438060975734514088814752333987356115506839217234829371862077930397597393853780555230713930437218847632878255132687731381665529856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (596010457366403258194436634438060975734514088814752333987356115506839217234829371862077930397597393853780555230713930437218847632878255132687731381665529856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625 : Int) * (298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928 : Int) = (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625 : Int) * 1 * 596010457366403258194436634438060975734514088814752333987356115506839217234829371862077930397597393853780555230713930437218847632878255132687731381665529856 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2)))) = N3.frac (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625) (298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G024082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G024082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G024082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825466752847 : Int) * 549755813888 - (412733376423 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G024082F02LogUp - q11EdgeS001G024082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825466752846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (412733376423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (825466752846 : Int) = (1 : Int) * 1099511627776 * (412733376423 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082F02LogUp - q11EdgeS001G024082F02LogDown) / q11EdgeS001G024082F02LogDown) = N3.frac (1) (825466752846) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-130458860629379567023218019957916391538911758586205295657451876548423635355550358616044492557182449864237192646877341199597527465837240 : Int) * 298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928 - (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625 : Int) * 455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323) * (22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456 : Int) = (-6578100263400449908099016897143825853147207756772574379203802319530206759334420371805675503721482760976273660500462577984475640892017815961814372599188690405 : Int) * 455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 * 298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) = N3.frac (-6578100263400449908099016897143825853147207756772574379203802319530206759334420371805675503721482760976273660500462577984475640892017815961814372599188690405) (22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2188339482174541992233830492579016453340415231644436345912285847379046427110760766667366058378934828126006257665871269400875628840047151814315572566425600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6578100263400449908099016897143825853147207756772574379203802319530206759334420371805675503721482760976273660500462577984475640892017815961814372599188690405 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456) * (2188339482174541992233830492579016453340415231644436345912285847379046427110760766667366058378934828126006257665871269400875628840047151814315572566425600000000000000000000 : Int) = (6956870183691452677600112334371809431085190534893999590881528595192688013480950169973545126376922754976942184961411100075033300258591117782538925726000117118449042542846251 : Int) * 22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) + ((q11EdgeS001G024082F02LogK : Rat) * L2.lo)) = N3.frac (6956870183691452677600112334371809431085190534893999590881528595192688013480950169973545126376922754976942184961411100075033300258591117782538925726000117118449042542846251) (2188339482174541992233830492579016453340415231644436345912285847379046427110760766667366058378934828126006257665871269400875628840047151814315572566425600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-130458860629379567023218019957916391538911758586205295657451876548423635355550358616044492557182449864237192646877341199597527465837240 : Int) * 298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928 + (6001944218249575844420533429320131233265741185749297133830273848050424222489173308687433698436711386798982154096530942132015661421908072509765625 : Int) * 455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323) * (22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456 : Int) = (-6578100262476150498488582217103063705031907546849650236598410560920344586734655041542342814183617971417020106933419326253609875803687404102840529432684784155 : Int) * 455079950168571758128956458657761030358209630813187017224483124296867899015901588832769976245311157607136131265401416956736448851980323 * 298005228683201629097218317219030487867257044407376166993678057753419608617414685931038965198798696926890277615356965218609423816439127566343865690832764928 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) = N3.frac (-6578100262476150498488582217103063705031907546849650236598410560920344586734655041542342814183617971417020106933419326253609875803687404102840529432684784155) (22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825466752846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2549600289845169493387312269540594173975421379929773873168134494112589984837881201854444480034166629263394597375831813536991737096201424734275295354902544384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6578100262476150498488582217103063705031907546849650236598410560920344586734655041542342814183617971417020106933419326253609875803687404102840529432684784155 : Int) * 825466752846 + (1 : Int) * 22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456) * (2549600289845169493387312269540594173975421379929773873168134494112589984837881201854444480034166629263394597375831813536991737096201424734275295354902544384 : Int) = (-730900029160928044913681559311590837127131559041413149600191005140070376368073453016399725375675184599221598772921671233109463245914907980279375792379468291 : Int) * 22946402608606525440485810425865347565778792419367964858513210447013309863540930816690000320307499663370551376382486321832925633865812822608477658194122899456 * 825466752846 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) + ((q11EdgeS001G024082F02LogUp - q11EdgeS001G024082F02LogDown) / q11EdgeS001G024082F02LogDown)) = N3.frac (-730900029160928044913681559311590837127131559041413149600191005140070376368073453016399725375675184599221598772921671233109463245914907980279375792379468291) (2549600289845169493387312269540594173975421379929773873168134494112589984837881201854444480034166629263394597375831813536991737096201424734275295354902544384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2549600289845169493387312269540594173975421379929773873168134494112589984837881201854444480034166629263394597375831813536991737096201424734275295354902544384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (243148831352726888025981165842112939260046136849381816212476205264338491901195640740818450930992758680667361962874585488986180982227461312701730285158400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-730900029160928044913681559311590837127131559041413149600191005140070376368073453016399725375675184599221598772921671233109463245914907980279375792379468291 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2549600289845169493387312269540594173975421379929773873168134494112589984837881201854444480034166629263394597375831813536991737096201424734275295354902544384) * (243148831352726888025981165842112939260046136849381816212476205264338491901195640740818450930992758680667361962874585488986180982227461312701730285158400000000000000000000 : Int) = (772985575975805752358571887415198065506631006460182273872299983953837219456061611188199202950967071330746020831284746508345332750534698432794146902908383771843281010787181 : Int) * 2549600289845169493387312269540594173975421379929773873168134494112589984837881201854444480034166629263394597375831813536991737096201424734275295354902544384 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) + ((q11EdgeS001G024082F02LogUp - q11EdgeS001G024082F02LogDown) / q11EdgeS001G024082F02LogDown)) + ((q11EdgeS001G024082F02LogK : Rat) * L2.hi)) = N3.frac (772985575975805752358571887415198065506631006460182273872299983953837219456061611188199202950967071330746020831284746508345332750534698432794146902908383771843281010787181) (243148831352726888025981165842112939260046136849381816212476205264338491901195640740818450930992758680667361962874585488986180982227461312701730285158400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2188339482174541992233830492579016453340415231644436345912285847379046427110760766667366058378934828126006257665871269400875628840047151814315572566425600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495417288864 : Int) * 2188339482174541992233830492579016453340415231644436345912285847379046427110760766667366058378934828126006257665871269400875628840047151814315572566425600000000000000000000 ≤ (6956870183691452677600112334371809431085190534893999590881528595192688013480950169973545126376922754976942184961411100075033300258591117782538925726000117118449042542846251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322036351276122453324019348143373673803385127082467076739623662282165689813712477331643950161500191624817119775847557000137136774756411205526035308030966793555661109067776 rfl
  have hInt115 : (6956870183691452677600112334371809431085190534893999590881528595192688013480950169973545126376922754976942184961411100075033300258591117782538925726000117118449042542846251 : Int) * 1099511627776 < ((3495417288864 : Int)+1) * 2188339482174541992233830492579016453340415231644436345912285847379046427110760766667366058378934828126006257665871269400875628840047151814315572566425600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1866303130898419538909811144435642779537030104561969269172662185096880737297048289335722108217434636501189137890023712400738492065290740608789537258394633206444338890932223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) + ((q11EdgeS001G024082F02LogK : Rat) * L2.lo))) = N3.frac (3495417288864) 1099511627776 := root129_rdn_cert (3495417288864 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (243148831352726888025981165842112939260046136849381816212476205264338491901195640740818450930992758680667361962874585488986180982227461312701730285158400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495417288910 : Int)-1) * 243148831352726888025981165842112939260046136849381816212476205264338491901195640740818450930992758680667361962874585488986180982227461312701730285158400000000000000000000 < (772985575975805752358571887415198065506631006460182273872299983953837219456061611188199202950967071330746020831284746508345332750534698432794146902908383771843281010787181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186824320874225696063508078102279826503192776977510007315996544897119773801341031787831720754873817528623980461080373009642074597204241640352061948522900139203996424339455 rfl
  have hInt119 : (772985575975805752358571887415198065506631006460182273872299983953837219456061611188199202950967071330746020831284746508345332750534698432794146902908383771843281010787181 : Int) * 1099511627776 ≤ (3495417288910 : Int) * 243148831352726888025981165842112939260046136849381816212476205264338491901195640740818450930992758680667361962874585488986180982227461312701730285158400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56324510478501191962473087739833112756853359871871808896479660367218718099854608952986730176118941152043381501794212479344106385023219672349668336635499860796003575660544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) + ((q11EdgeS001G024082F02LogUp - q11EdgeS001G024082F02LogDown) / q11EdgeS001G024082F02LogDown)) + ((q11EdgeS001G024082F02LogK : Rat) * L2.hi))) = N3.frac (3495417288910) 1099511627776 := root129_rup_cert (3495417288910 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082F02LogPositive.lo = N3.frac (109231790277) (34359738368) := rfl
  have hBridge122 : q11EdgeS001G024082F02LogPositive.hi = N3.frac (1747708644455) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495417288864 : Int) * 34359738368 = (109231790277 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) + ((q11EdgeS001G024082F02LogK : Rat) * L2.lo))) = q11EdgeS001G024082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495417288910 : Int) * 549755813888 = (1747708644455 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082F02LogY * q11EdgeS001G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F02LogY) * q11EdgeS001G024082F02LogP6) / ((1 : Rat) - (q11EdgeS001G024082F02LogY ^ 2))))) + ((q11EdgeS001G024082F02LogUp - q11EdgeS001G024082F02LogDown) / q11EdgeS001G024082F02LogDown)) + ((q11EdgeS001G024082F02LogK : Rat) * L2.hi))) = q11EdgeS001G024082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082F02LogValue : QI := ⟨((109231790277 : Rat) / 34359738368), ((1747708644455 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082F02LogValue_exact : logI q11EdgeS001G024082F02LogArgument = q11EdgeS001G024082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082F02LogArgument q11EdgeS001G024082F02LogK q11EdgeS001G024082F02LogPositive q11EdgeS001G024082F02LogValue q11EdgeS001G024082F02LogK_exact q11EdgeS001G024082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F02LogArgument = N3.frac (37722145706376030815669011353770793000018041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (37722145706376030815669011353770793000018041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37722145706376030815669011353770793000018040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F02LogPositive.lo = N3.frac (109231790277) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G024082F02LogPositive.hi = N3.frac (1747708644455) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G024082F02LogValue.lo = N3.frac (109231790277) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G024082F02LogValue.hi = N3.frac (1747708644455) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109231790277 : Int) * 34359738368 = (109231790277 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G024082F02LogPositive.lo = q11EdgeS001G024082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747708644455 : Int) * 549755813888 = (1747708644455 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G024082F02LogPositive.hi = q11EdgeS001G024082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082F02AtanMagnitude : Rat := ((6140200276690342973429 : Rat) / 141726033275000000000)
def q11EdgeS001G024082F02AtanReduced : Rat := ((141726033275000000000 : Rat) / 6140200276690342973429)
def q11EdgeS001G024082F02AtanRatio : Rat := ((141726033275000000000 : Rat) / 6140200276690342973429)
def q11EdgeS001G024082F02AtanDown : Rat := ((25378556809 : Rat) / 1099511627776)
def q11EdgeS001G024082F02AtanUp : Rat := ((12689278405 : Rat) / 549755813888)
def q11EdgeS001G024082F02AtanIndex : Nat := 0
theorem q11EdgeS001G024082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082F02AtanArgument = q11EdgeS001G024082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082F02AtanArgument = N3.frac (6140200276690342973429) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (6140200276690342973429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6140200276690342973429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082F02AtanMagnitude = N3.frac (6140200276690342973429) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6140200276690342973429 : Int) * 141726033275000000000 = (6140200276690342973429 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082F02AtanArgument = q11EdgeS001G024082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082F02AtanMagnitude = q11EdgeS001G024082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G024082F02AtanMagnitude = N3.frac (6140200276690342973429) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (6140200276690342973429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5998474243415342973428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (6140200276690342973429 : Int) = (141726033275000000000 : Int) * 1 * (6140200276690342973429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082F02AtanMagnitude) = N3.frac (141726033275000000000) (6140200276690342973429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082F02AtanReduced = N3.frac (141726033275000000000) (6140200276690342973429) := rfl
  have hInt14 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 6140200276690342973429 = (141726033275000000000 : Int) * 6140200276690342973429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082F02AtanMagnitude) = q11EdgeS001G024082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082F02AtanIndex_exact : atIdx q11EdgeS001G024082F02AtanReduced = q11EdgeS001G024082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G024082F02AtanReduced = N3.frac (141726033275000000000) (6140200276690342973429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6140200276690342973429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6140200276690342973428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 6140200276690342973429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006392010490342973428 rfl
  have hBridge13 : q11EdgeS001G024082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082F02AtanIndex]
theorem q11EdgeS001G024082F02AtanRatio_exact : (q11EdgeS001G024082F02AtanReduced - (q11EdgeS001G024082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082F02AtanReduced * ((q11EdgeS001G024082F02AtanIndex : Rat) / 4)) = q11EdgeS001G024082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G024082F02AtanReduced = N3.frac (141726033275000000000) (6140200276690342973429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 6140200276690342973429) * (6140200276690342973429 : Int) = (141726033275000000000 : Int) * 6140200276690342973429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082F02AtanReduced - ((q11EdgeS001G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (6140200276690342973429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6140200276690342973429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082F02AtanReduced * ((q11EdgeS001G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082F02AtanReduced * ((q11EdgeS001G024082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (6140200276690342973429 : Int) = (141726033275000000000 : Int) * 6140200276690342973429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F02AtanReduced - ((q11EdgeS001G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F02AtanReduced * ((q11EdgeS001G024082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (6140200276690342973429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082F02AtanRatio = N3.frac (141726033275000000000) (6140200276690342973429) := rfl
  have hInt35 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6140200276690342973429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 6140200276690342973429 = (141726033275000000000 : Int) * 6140200276690342973429 := rfl
  have hBridge38 : ((q11EdgeS001G024082F02AtanReduced - ((q11EdgeS001G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F02AtanReduced * ((q11EdgeS001G024082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082F02AtanDown_exact : rdn q11EdgeS001G024082F02AtanRatio = q11EdgeS001G024082F02AtanDown := by
  have hBridge1 : q11EdgeS001G024082F02AtanRatio = N3.frac (141726033275000000000) (6140200276690342973429) := rfl
  have hInt2 : 0 < (6140200276690342973429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25378556809 : Int) * 6140200276690342973429 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807402593538145971939 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((25378556809 : Int)+1) * 6140200276690342973429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2332797683152197001489 rfl
  have hBridge5 : (rdn q11EdgeS001G024082F02AtanRatio) = N3.frac (25378556809) 1099511627776 := root129_rdn_cert (25378556809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25378556809 : Int) * 1099511627776 = (25378556809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082F02AtanRatio) = q11EdgeS001G024082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082F02AtanUp_exact : rup q11EdgeS001G024082F02AtanRatio = q11EdgeS001G024082F02AtanUp := by
  have hBridge1 : q11EdgeS001G024082F02AtanRatio = N3.frac (141726033275000000000) (6140200276690342973429) := rfl
  have hInt2 : 0 < (6140200276690342973429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25378556810 : Int)-1) * 6140200276690342973429 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3807402593538145971938 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (25378556810 : Int) * 6140200276690342973429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2332797683152197001490 rfl
  have hBridge5 : (rup q11EdgeS001G024082F02AtanRatio) = N3.frac (25378556810) 1099511627776 := root129_rup_cert (25378556810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F02AtanUp = N3.frac (12689278405) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25378556810 : Int) * 549755813888 = (12689278405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082F02AtanRatio) = q11EdgeS001G024082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082F02AtanH0 : Rat := ((8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G024082F02AtanH1 : Rat := ((2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G024082F02AtanH2 : Rat := ((1223959259921325046951529867774285049632314099040826749838785420561785413493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G024082F02AtanH3 : Rat := ((144628733393596719937081943533674459052304359837855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G024082F02AtanH4 : Rat := ((13292387375449552159405607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F02AtanP1 : Rat := ((644071145707640262481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082F02AtanP2 : Rat := ((414827640733152373709231162574178576275361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082F02AtanP3 : Rat := ((267178513838198829367154324959000886512838105906808337373030641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082F02AtanP4 : Rat := ((172081971516233338429909221845685796666360452966485759187546865452564549807695680321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082F02AtanP5 : Rat := ((110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082F02AtanP6 : Rat := ((71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082F02AtanH6_exact : hsum (-q11EdgeS001G024082F02AtanDown ^ 2) 6 0 = q11EdgeS001G024082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge8 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (-644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082F02AtanH5_exact : hsum (-q11EdgeS001G024082F02AtanDown ^ 2) 5 1 = q11EdgeS001G024082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge8 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (-644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-644071145707640262481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH6)) = q11EdgeS001G024082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F02AtanDown ^ 2) 5 0 q11EdgeS001G024082F02AtanH6 q11EdgeS001G024082F02AtanH5 q11EdgeS001G024082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eefc2778f9c439ef : q11EdgeS001G024082F02AtanH4 = N3.frac (13292387375449552159405607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanH4_exact : hsum (-q11EdgeS001G024082F02AtanDown ^ 2) 4 2 = q11EdgeS001G024082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge8 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (-644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F02AtanH4 = N3.frac (13292387375449552159405607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eefc2778f9c439ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-644071145707640262481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-644071145707640262481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH5) = N3.frac (-644071145707640262481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-644071145707640262481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292387375449552159405607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH5)) = N3.frac (13292387375449552159405607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292387375449552159405607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292387375449552159405607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH5)) = q11EdgeS001G024082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F02AtanDown ^ 2) 4 1 q11EdgeS001G024082F02AtanH5 q11EdgeS001G024082F02AtanH4 q11EdgeS001G024082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a4c18abeec6ba68 : q11EdgeS001G024082F02AtanH3 = N3.frac (144628733393596719937081943533674459052304359837855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanH3_exact : hsum (-q11EdgeS001G024082F02AtanDown ^ 2) 3 3 = q11EdgeS001G024082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge8 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (-644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F02AtanH3 = N3.frac (144628733393596719937081943533674459052304359837855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a4c18abeec6ba68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F02AtanH4 = N3.frac (13292387375449552159405607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eefc2778f9c439ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-644071145707640262481 : Int) * (13292387375449552159405607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8561243166095566440407843605365699090423130967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH4) = N3.frac (-8561243166095566440407843605365699090423130967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8561243166095566440407843605365699090423130967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144628733393596719937081943533674459052304359837855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH4)) = N3.frac (144628733393596719937081943533674459052304359837855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144628733393596719937081943533674459052304359837855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144628733393596719937081943533674459052304359837855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH4)) = q11EdgeS001G024082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F02AtanDown ^ 2) 3 2 q11EdgeS001G024082F02AtanH4 q11EdgeS001G024082F02AtanH3 q11EdgeS001G024082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ffb4b160505f5fd : q11EdgeS001G024082F02AtanH2 = N3.frac (1223959259921325046951529867774285049632314099040826749838785420561785413493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanH2_exact : hsum (-q11EdgeS001G024082F02AtanDown ^ 2) 2 4 = q11EdgeS001G024082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge8 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (-644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F02AtanH2 = N3.frac (1223959259921325046951529867774285049632314099040826749838785420561785413493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ffb4b160505f5fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F02AtanH3 = N3.frac (144628733393596719937081943533674459052304359837855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a4c18abeec6ba68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-644071145707640262481 : Int) * (144628733393596719937081943533674459052304359837855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-93151194019058689939060048111496367226448298795437627897535386800018255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH3) = N3.frac (-93151194019058689939060048111496367226448298795437627897535386800018255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-93151194019058689939060048111496367226448298795437627897535386800018255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223959259921325046951529867774285049632314099040826749838785420561785413493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH3)) = N3.frac (1223959259921325046951529867774285049632314099040826749838785420561785413493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223959259921325046951529867774285049632314099040826749838785420561785413493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223959259921325046951529867774285049632314099040826749838785420561785413493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH3)) = q11EdgeS001G024082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F02AtanDown ^ 2) 2 3 q11EdgeS001G024082F02AtanH3 q11EdgeS001G024082F02AtanH2 q11EdgeS001G024082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6731a2d995536e17 : q11EdgeS001G024082F02AtanH1 = N3.frac (2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanH1_exact : hsum (-q11EdgeS001G024082F02AtanDown ^ 2) 1 5 = q11EdgeS001G024082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge8 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (-644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F02AtanH1 = N3.frac (2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6731a2d995536e17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F02AtanH2 = N3.frac (1223959259921325046951529867774285049632314099040826749838785420561785413493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ffb4b160505f5fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-644071145707640262481 : Int) * (1223959259921325046951529867774285049632314099040826749838785420561785413493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-788316842837003284864027561073182617989372666552793548099982762821699913953312763967183639056133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH2) = N3.frac (-788316842837003284864027561073182617989372666552793548099982762821699913953312763967183639056133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-788316842837003284864027561073182617989372666552793548099982762821699913953312763967183639056133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH2)) = N3.frac (2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH2)) = q11EdgeS001G024082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F02AtanDown ^ 2) 1 4 q11EdgeS001G024082F02AtanH2 q11EdgeS001G024082F02AtanH1 q11EdgeS001G024082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d896a9e91efe4b0a : q11EdgeS001G024082F02AtanH0 = N3.frac (8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanH0_exact : hsum (-q11EdgeS001G024082F02AtanDown ^ 2) 0 6 = q11EdgeS001G024082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge8 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (-644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F02AtanH0 = N3.frac (8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d896a9e91efe4b0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F02AtanH1 = N3.frac (2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6731a2d995536e17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-644071145707640262481 : Int) * (2466276709645814141881386043064759509748134350655381155740733074271842083362686522512554026772689147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1588457666013648756983277706847624761275555941999753511487183689709108864551675358648882322809951400760482564305299993707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH1) = N3.frac (-1588457666013648756983277706847624761275555941999753511487183689709108864551675358648882322809951400760482564305299993707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1588457666013648756983277706847624761275555941999753511487183689709108864551675358648882322809951400760482564305299993707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH1)) = N3.frac (8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F02AtanDown ^ 2)) * q11EdgeS001G024082F02AtanH1)) = q11EdgeS001G024082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F02AtanDown ^ 2) 0 5 q11EdgeS001G024082F02AtanH1 q11EdgeS001G024082F02AtanH0 q11EdgeS001G024082F02AtanH1_exact hBridge33
theorem q11EdgeS001G024082F02AtanP0_exact : (q11EdgeS001G024082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c03cbe17c71735f4 : q11EdgeS001G024082F02AtanP1 = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanP1_exact : (q11EdgeS001G024082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G024082F02AtanP1 = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c03cbe17c71735f4
  have hBridge2 : q11EdgeS001G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge10 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (644071145707640262481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F02AtanP0 * (q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (644071145707640262481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (644071145707640262481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F02AtanP0 * (q11EdgeS001G024082F02AtanDown ^ 2)) = q11EdgeS001G024082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02AtanDown ^ 2) 0 q11EdgeS001G024082F02AtanP0 q11EdgeS001G024082F02AtanP1 q11EdgeS001G024082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a665e4f07260592a : q11EdgeS001G024082F02AtanP2 = N3.frac (414827640733152373709231162574178576275361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanP2_exact : (q11EdgeS001G024082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G024082F02AtanP2 = N3.frac (414827640733152373709231162574178576275361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a665e4f07260592a
  have hBridge2 : q11EdgeS001G024082F02AtanP1 = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c03cbe17c71735f4
  have hBridge3 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge10 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (644071145707640262481 : Int) * (644071145707640262481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (414827640733152373709231162574178576275361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F02AtanP1 * (q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (414827640733152373709231162574178576275361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (414827640733152373709231162574178576275361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (414827640733152373709231162574178576275361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F02AtanP1 * (q11EdgeS001G024082F02AtanDown ^ 2)) = q11EdgeS001G024082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02AtanDown ^ 2) 1 q11EdgeS001G024082F02AtanP1 q11EdgeS001G024082F02AtanP2 q11EdgeS001G024082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_410d82d9d2a5f191 : q11EdgeS001G024082F02AtanP3 = N3.frac (267178513838198829367154324959000886512838105906808337373030641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanP3_exact : (q11EdgeS001G024082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G024082F02AtanP3 = N3.frac (267178513838198829367154324959000886512838105906808337373030641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_410d82d9d2a5f191
  have hBridge2 : q11EdgeS001G024082F02AtanP2 = N3.frac (414827640733152373709231162574178576275361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a665e4f07260592a
  have hBridge3 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge10 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (414827640733152373709231162574178576275361 : Int) * (644071145707640262481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (267178513838198829367154324959000886512838105906808337373030641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F02AtanP2 * (q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (267178513838198829367154324959000886512838105906808337373030641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267178513838198829367154324959000886512838105906808337373030641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (267178513838198829367154324959000886512838105906808337373030641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F02AtanP2 * (q11EdgeS001G024082F02AtanDown ^ 2)) = q11EdgeS001G024082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02AtanDown ^ 2) 2 q11EdgeS001G024082F02AtanP2 q11EdgeS001G024082F02AtanP3 q11EdgeS001G024082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ed46122f66c73ff : q11EdgeS001G024082F02AtanP4 = N3.frac (172081971516233338429909221845685796666360452966485759187546865452564549807695680321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanP4_exact : (q11EdgeS001G024082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G024082F02AtanP4 = N3.frac (172081971516233338429909221845685796666360452966485759187546865452564549807695680321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ed46122f66c73ff
  have hBridge2 : q11EdgeS001G024082F02AtanP3 = N3.frac (267178513838198829367154324959000886512838105906808337373030641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_410d82d9d2a5f191
  have hBridge3 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge10 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267178513838198829367154324959000886512838105906808337373030641 : Int) * (644071145707640262481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (172081971516233338429909221845685796666360452966485759187546865452564549807695680321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F02AtanP3 * (q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (172081971516233338429909221845685796666360452966485759187546865452564549807695680321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172081971516233338429909221845685796666360452966485759187546865452564549807695680321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (172081971516233338429909221845685796666360452966485759187546865452564549807695680321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F02AtanP3 * (q11EdgeS001G024082F02AtanDown ^ 2)) = q11EdgeS001G024082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02AtanDown ^ 2) 3 q11EdgeS001G024082F02AtanP3 q11EdgeS001G024082F02AtanP4 q11EdgeS001G024082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5182372008cf4e61 : q11EdgeS001G024082F02AtanP5 = N3.frac (110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanP5_exact : (q11EdgeS001G024082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G024082F02AtanP5 = N3.frac (110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5182372008cf4e61
  have hBridge2 : q11EdgeS001G024082F02AtanP4 = N3.frac (172081971516233338429909221845685796666360452966485759187546865452564549807695680321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ed46122f66c73ff
  have hBridge3 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge10 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172081971516233338429909221845685796666360452966485759187546865452564549807695680321 : Int) * (644071145707640262481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F02AtanP4 * (q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F02AtanP4 * (q11EdgeS001G024082F02AtanDown ^ 2)) = q11EdgeS001G024082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02AtanDown ^ 2) 4 q11EdgeS001G024082F02AtanP4 q11EdgeS001G024082F02AtanP5 q11EdgeS001G024082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa1ee8999b829853 : q11EdgeS001G024082F02AtanP6 = N3.frac (71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanP6_exact : (q11EdgeS001G024082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G024082F02AtanP6 = N3.frac (71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa1ee8999b829853
  have hBridge2 : q11EdgeS001G024082F02AtanP5 = N3.frac (110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5182372008cf4e61
  have hBridge3 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25378556809 : Int) * (25378556809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (644071145707640262481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F02AtanDown ^ 2) = (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanDown) := pow_two q11EdgeS001G024082F02AtanDown
  have hBridge10 : (q11EdgeS001G024082F02AtanDown ^ 2) = N3.frac (644071145707640262481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110833032550089923861719459919193730537023516355280035266279617100818413956393655516413806841122306336401 : Int) * (644071145707640262481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F02AtanP5 * (q11EdgeS001G024082F02AtanDown ^ 2)) = N3.frac (71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F02AtanP5 * (q11EdgeS001G024082F02AtanDown ^ 2)) = q11EdgeS001G024082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F02AtanDown ^ 2) 5 q11EdgeS001G024082F02AtanP5 q11EdgeS001G024082F02AtanP6 q11EdgeS001G024082F02AtanP5_exact hBridge19
def q11EdgeS001G024082F02AtanSeries : QI := ⟨((3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Rat) / (45045 * 2 ^ 520)), ((3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082F02AtanShifted : QI := ⟨((3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Rat) / (45045 * 2 ^ 520)), ((3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082F02AtanPositive : QI := ⟨((4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G024082F02AtanValue : QI := ⟨((26589605857 : Rat) / 17179869184), ((850867387425 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a21486e78e92d5db : q11EdgeS001G024082F02AtanSeries.lo = N3.frac (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3895e13975c72051 : q11EdgeS001G024082F02AtanSeries.hi = N3.frac (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanSeries_exact : atser q11EdgeS001G024082F02AtanRatio = q11EdgeS001G024082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082F02AtanRatio q11EdgeS001G024082F02AtanDown q11EdgeS001G024082F02AtanUp q11EdgeS001G024082F02AtanH0 q11EdgeS001G024082F02AtanP6 q11EdgeS001G024082F02AtanSeries
    q11EdgeS001G024082F02AtanDown_exact q11EdgeS001G024082F02AtanUp_exact q11EdgeS001G024082F02AtanH0_exact q11EdgeS001G024082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F02AtanDown = N3.frac (25378556809) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082F02AtanUp = N3.frac (12689278405) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G024082F02AtanH0 = N3.frac (8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d896a9e91efe4b0a
  have hBridge7 : q11EdgeS001G024082F02AtanP6 = N3.frac (71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa1ee8999b829853
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25378556809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25378556809 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25378556809 : Int) * (8945907369905124614400776653283588519791155016211259718446747486723634901423803064033072266792867634524644008321264764554133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (227034218395188981966794329789078447636900048394642770710054126333093741628759101045391589177605195498801127675682686549967073896241597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanH0) = N3.frac (227034218395188981966794329789078447636900048394642770710054126333093741628759101045391589177605195498801127675682686549967073896241597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25378556809 : Int) * (71384358256788603359891324720597177269006011597980345311713053482374741287541760471212726943768636803990769569659893124870881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1811631991293917780272770256487941515726512540301857063158746540909302651992556372078542799866237297682567943435242080478404184248378729 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanP6) = N3.frac (1811631991293917780272770256487941515726512540301857063158746540909302651992556372078542799866237297682567943435242080478404184248378729) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1811631991293917780272770256487941515726512540301857063158746540909302651992556372078542799866237297682567943435242080478404184248378729 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1811631991293917780272770256487941515726512540301857063158746540909302651992556372078542799866237297682567943435242080478404184248378729 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanP6) / (13 : Rat)) = N3.frac (1811631991293917780272770256487941515726512540301857063158746540909302651992556372078542799866237297682567943435242080478404184248378729) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((227034218395188981966794329789078447636900048394642770710054126333093741628759101045391589177605195498801127675682686549967073896241597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1811631991293917780272770256487941515726512540301857063158746540909302651992556372078542799866237297682567943435242080478404184248378729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanH0) - ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanP6) / (13 : Rat))) = N3.frac (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((227034218395188981966794329789078447636900048394642770710054126333093741628759101045391589177605195498801127675682686549967073896241597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1811631991293917780272770256487941515726512540301857063158746540909302651992556372078542799866237297682567943435242080478404184248378729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3568077871201617279567914597137168994831451052715192702211383446604942361314506023159581465394624901114735148442439230308232148505150131356061206474362024335921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanH0) + ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanP6) / (13 : Rat))) = N3.frac (3568077871201617279567914597137168994831451052715192702211383446604942361314506023159581465394624901114735148442439230308232148505150131356061206474362024335921) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12689278405 : Int) * 1099511627776 - (25378556809 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082F02AtanUp - q11EdgeS001G024082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3568077871201617279567914597137168994831451052715192702211383446604942361314506023159581465394624901114735148442439230308232148505150131356061206474362024335921 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanH0) + ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F02AtanUp - q11EdgeS001G024082F02AtanDown)) = N3.frac (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082F02AtanSeries.lo = N3.frac (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21486e78e92d5db
  have hBridge52 : q11EdgeS001G024082F02AtanSeries.hi = N3.frac (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3895e13975c72051
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanH0) - ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanP6) / (13 : Rat))) = q11EdgeS001G024082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanH0) + ((q11EdgeS001G024082F02AtanDown * q11EdgeS001G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F02AtanUp - q11EdgeS001G024082F02AtanDown)) = q11EdgeS001G024082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_863ef37c7cf9c197 : q11EdgeS001G024082F02AtanShifted.lo = N3.frac (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10ef2f58ec1a61ed : q11EdgeS001G024082F02AtanShifted.hi = N3.frac (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanShifted_exact : atanS q11EdgeS001G024082F02AtanReduced = q11EdgeS001G024082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082F02AtanReduced q11EdgeS001G024082F02AtanRatio q11EdgeS001G024082F02AtanIndex q11EdgeS001G024082F02AtanSeries q11EdgeS001G024082F02AtanShifted
    q11EdgeS001G024082F02AtanIndex_exact q11EdgeS001G024082F02AtanRatio_exact q11EdgeS001G024082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F02AtanSeries.lo = N3.frac (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21486e78e92d5db
  have hBridge5 : q11EdgeS001G024082F02AtanSeries.hi = N3.frac (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3895e13975c72051
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082F02AtanSeries.lo) = N3.frac (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082F02AtanSeries.hi) = N3.frac (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082F02AtanShifted.lo = N3.frac (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_863ef37c7cf9c197
  have hBridge17 : q11EdgeS001G024082F02AtanShifted.hi = N3.frac (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10ef2f58ec1a61ed
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082F02AtanSeries.lo) = q11EdgeS001G024082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082F02AtanSeries.hi) = q11EdgeS001G024082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e8e5f262c2234d0c : q11EdgeS001G024082F02AtanPositive.lo = N3.frac (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70b9845911911049 : q11EdgeS001G024082F02AtanPositive.hi = N3.frac (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F02AtanPositive_exact : atanP q11EdgeS001G024082F02AtanMagnitude = q11EdgeS001G024082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082F02AtanMagnitude q11EdgeS001G024082F02AtanReduced q11EdgeS001G024082F02AtanShifted q11EdgeS001G024082F02AtanPositive
    q11EdgeS001G024082F02AtanReduced_exact q11EdgeS001G024082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F02AtanMagnitude = N3.frac (6140200276690342973429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (6140200276690342973429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5998474243415342973428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082F02AtanShifted.lo = N3.frac (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_863ef37c7cf9c197
  have hBridge24 : q11EdgeS001G024082F02AtanShifted.hi = N3.frac (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10ef2f58ec1a61ed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3568077871342236443016898467199753042047484228957638305547727072095393086560830893134717807752944089527230144283333634420595909833475585420534747285983865313841 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F02AtanShifted.hi) = N3.frac (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3568077871201617279555359987437502144614160754837731267507398714700650491866815909631079998016316485456230846839366205835291952657143903738345865477520759743951 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F02AtanShifted.lo) = N3.frac (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082F02AtanPositive.lo = N3.frac (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8e5f262c2234d0c
  have hBridge46 : q11EdgeS001G024082F02AtanPositive.hi = N3.frac (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70b9845911911049
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F02AtanShifted.hi) = q11EdgeS001G024082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F02AtanShifted.lo) = q11EdgeS001G024082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082F02AtanValue_exact : atanI q11EdgeS001G024082F02AtanArgument = q11EdgeS001G024082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082F02AtanArgument q11EdgeS001G024082F02AtanMagnitude q11EdgeS001G024082F02AtanPositive q11EdgeS001G024082F02AtanValue
    q11EdgeS001G024082F02AtanMagnitude_exact q11EdgeS001G024082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F02AtanArgument = N3.frac (6140200276690342973429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (6140200276690342973429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6140200276690342973429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F02AtanPositive.lo = N3.frac (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8e5f262c2234d0c
  have hBridge10 : q11EdgeS001G024082F02AtanPositive.hi = N3.frac (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70b9845911911049
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701734774848 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2286453314421906082329979111046669708232496849354056511883722463671534464237802074571840588959103846353600547443613865162936315476966637495569235983465068480112748749737951232 rfl
  have hInt13 : (4564218911195367886455849782030603932985017494088310240136903101685243014604624677805376016510021719078020215047682083679626640099822327257451204314737273624194096220599124307 : Int) * 1099511627776 < ((1701734774848 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 662544284231728128364903486825314367999475969926140556961774729846272472943169231922497437217303208823633266286905002809267510945221513106174434521803769919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G024082F02AtanPositive.lo) = N3.frac (1701734774848) 1099511627776 := root129_rdn_cert (1701734774848 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701734774850 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2286453330897481080754598938811634102272841103100206932222004268673039415367059073433156783591434993952459634463823634752271775752429573075225011558566848185878453218101428223 rfl
  have hInt17 : (4564218911198049984162350798766895993531162414015076834675021132998798361572502046728585584371139962223784585870168111962892416505975144407717742585345816946208590024785624749 : Int) * 1099511627776 ≤ (1701734774850 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 662544267756153129940283659060349973959131716179990136623492924844767521813912233061181242584972061224774179266695233219932050669758577526518658946701990214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G024082F02AtanPositive.hi) = N3.frac (1701734774850) 1099511627776 := root129_rup_cert (1701734774850 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082F02AtanValue.lo = N3.frac (26589605857) (17179869184) := rfl
  have hBridge20 : q11EdgeS001G024082F02AtanValue.hi = N3.frac (850867387425) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701734774848 : Int) * 17179869184 = (26589605857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082F02AtanPositive.lo) = q11EdgeS001G024082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701734774850 : Int) * 549755813888 = (850867387425 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082F02AtanPositive.hi) = q11EdgeS001G024082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082F02 : EV := ⟨⟨((3368733694847 : Rat) / 1099511627776), ((3368733694961 : Rat) / 1099511627776)⟩, ⟨((109231790277 : Rat) / 68719476736), ((1747708644455 : Rat) / 1099511627776)⟩, ⟨((26589605857 : Rat) / 17179869184), ((850867387425 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G024082F02AtU_exact : edge q11EdgeS001G024082F02U q11EdgeS001G024082Y = q11EdgeS001G024082F02 := by
  refine q11Edge082_exact q11EdgeS001G024082F02U q11EdgeS001G024082Y q11EdgeS001G024082F02LogArgument q11EdgeS001G024082F02AtanArgument q11EdgeS001G024082F02LogValue q11EdgeS001G024082F02AtanValue q11EdgeS001G024082F02
    q11EdgeS001G024082F02LogArgument_exact q11EdgeS001G024082F02AtanArgument_exact q11EdgeS001G024082F02LogValue_exact q11EdgeS001G024082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F02U = N3.frac (6140200276690342973429) (1253064208311491605000) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (1253064208311491605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253064208311491604999 rfl
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (6140200276690342973429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6140200276690342973429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082F02LogValue.lo = N3.frac (109231790277) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G024082F02LogValue.hi = N3.frac (1747708644455) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (109231790277 : Int) * (68719476736 : Int) = (109231790277 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.lo) = N3.frac (109231790277) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747708644455 : Int) * (1099511627776 : Int) = (1747708644455 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.hi) = N3.frac (1747708644455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082F02AtanValue.lo = N3.frac (26589605857) (17179869184) := rfl
  have hBridge37 : q11EdgeS001G024082F02AtanValue.hi = N3.frac (850867387425) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((109231790277 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (40512313541 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.lo) - (1 : Rat)) = N3.frac (40512313541) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2969307472819855351422648320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6140200276690342973429 : Int) * (40512313541 : Int) * (2969307472819855351422648320000 : Int) = (8577714441855659596771788962141 : Int) * 1253064208311491605000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.lo) - (1 : Rat))) = N3.frac (8577714441855659596771788962141) (2969307472819855351422648320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67273372431074847805669376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (26589605857 : Int) * (67273372431074847805669376 : Int) = (11776373013932240286484375 : Int) * 250612841662298321 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082F02AtanValue.lo) = N3.frac (11776373013932240286484375) (67273372431074847805669376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2969307472819855351422648320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67273372431074847805669376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86109916711775805191256801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8577714441855659596771788962141 : Int) * 67273372431074847805669376 + (11776373013932240286484375 : Int) * 2969307472819855351422648320000) * (86109916711775805191256801280000 : Int) = (263827476271647395873081879902089 : Int) * 2969307472819855351422648320000 * 67273372431074847805669376 := rfl
  have hBridge57 : ((q11EdgeS001G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F02AtanValue.lo)) = N3.frac (263827476271647395873081879902089) (86109916711775805191256801280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747708644455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648197016679 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.hi) - (1 : Rat)) = N3.frac (648197016679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6140200276690342973429 : Int) * (648197016679 : Int) * (1377758667388412883060108820480000 : Int) = (3980059501162250659265987966822291 : Int) * 1253064208311491605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.hi) - (1 : Rat))) = N3.frac (3980059501162250659265987966822291) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (850867387425 : Int) * (2152747917794395129781420032 : Int) = (376843936446274583021484375 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082F02AtanValue.hi) = N3.frac (376843936446274583021484375) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3980059501162250659265987966822291 : Int) * 2152747917794395129781420032 + (376843936446274583021484375 : Int) * 1377758667388412883060108820480000) * (1377758667388412883060108820480000 : Int) = (4221239620487866392399737966822291 : Int) * 1377758667388412883060108820480000 * 2152747917794395129781420032 := rfl
  have hBridge77 : ((q11EdgeS001G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F02AtanValue.hi)) = N3.frac (4221239620487866392399737966822291) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86109916711775805191256801280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3368733694847 : Int) * 86109916711775805191256801280000 ≤ (263827476271647395873081879902089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45102816882714797283176888664064 rfl
  have hInt80 : (263827476271647395873081879902089 : Int) * 1099511627776 < ((3368733694847 : Int)+1) * 86109916711775805191256801280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41007099829061007908079912615935 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F02AtanValue.lo))) = N3.frac (3368733694847) 1099511627776 := root129_rdn_cert (3368733694847 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377758667388412883060108820480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3368733694961 : Int)-1) * 1377758667388412883060108820480000 < (4221239620487866392399737966822291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624671323493868181368138750754815 rfl
  have hInt84 : (4221239620487866392399737966822291 : Int) * 1099511627776 ≤ (3368733694961 : Int) * 1377758667388412883060108820480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753087343894544701691970069725184 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F02AtanValue.hi))) = N3.frac (3368733694961) 1099511627776 := root129_rup_cert (3368733694961 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082F02.g.lo = N3.frac (3368733694847) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3368733694847 : Int) * 1099511627776 = (3368733694847 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F02AtanValue.lo))) = q11EdgeS001G024082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082F02.g.hi = N3.frac (3368733694961) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3368733694961 : Int) * 1099511627776 = (3368733694961 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F02AtanValue.hi))) = q11EdgeS001G024082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082F02.l.lo = N3.frac (109231790277) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (109231790277 : Int) * 68719476736 = (109231790277 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.lo) = q11EdgeS001G024082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082F02.l.hi = N3.frac (1747708644455) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747708644455 : Int) * 1099511627776 = (1747708644455 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F02LogValue.hi) = q11EdgeS001G024082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082F02.a.lo = N3.frac (26589605857) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (26589605857 : Int) * 17179869184 = (26589605857 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS001G024082F02AtanValue.lo = q11EdgeS001G024082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082F02.a.hi = N3.frac (850867387425) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (850867387425 : Int) * 549755813888 = (850867387425 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G024082F02AtanValue.hi = q11EdgeS001G024082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082F02_exact : edge (q11EdgeS001G024082X + frequencyEdge 2) q11EdgeS001G024082Y = q11EdgeS001G024082F02 := by
  rw [q11EdgeS001G024082F02U_exact]
  exact q11EdgeS001G024082F02AtU_exact

end Li2Lean.P0.Q11Data
end
