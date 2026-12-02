/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G037.Coordinates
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
def q11EdgeS004G037082F03U : Rat := ((36067875490003007779221 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082F03LogArgument : Rat := ((1352051091668474660293611383433315842279366841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082F03AtanArgument : Rat := ((12022625163334335926407 : Rat) / 2384194466950000000000)
theorem q11EdgeS004G037082F03U_exact : q11EdgeS004G037082X + frequencyEdge 3 = q11EdgeS004G037082F03U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 2 + (7 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (36067875490003007779221 : Int) * 6951124093976657645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G037082X + frequencyEdge 3) = N3.frac (36067875490003007779221) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082F03U = N3.frac (36067875490003007779221) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36067875490003007779221 : Int) * 6951124093976657645000 = (36067875490003007779221 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X + frequencyEdge 3) = q11EdgeS004G037082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082F03LogArgument_exact : q11EdgeS004G037082F03U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082F03LogArgument := by
  have hBridge1 : q11EdgeS004G037082F03U = N3.frac (36067875490003007779221) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36067875490003007779221 : Int) * (36067875490003007779221 : Int) * (48318126169862809623498142125536946025000000 : Int) = (1300891642362359708512888883433315842279366841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082F03U * q11EdgeS004G037082F03U) = N3.frac (1300891642362359708512888883433315842279366841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03U ^ 2) = (q11EdgeS004G037082F03U * q11EdgeS004G037082F03U) := pow_two q11EdgeS004G037082F03U
  have hBridge8 : (q11EdgeS004G037082F03U ^ 2) = N3.frac (1300891642362359708512888883433315842279366841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt10 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1430516680170000000 : Int) * (1430516680170000000 : Int) * (1932725046794512384939925685021477841 : Int) = (2046377972244598071228900000000000000 : Int) * 1390224818795331529 * 1390224818795331529 := rfl
  have hBridge14 : (q11EdgeS004G037082Y * q11EdgeS004G037082Y) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G037082Y ^ 2) = (q11EdgeS004G037082Y * q11EdgeS004G037082Y) := pow_two q11EdgeS004G037082Y
  have hBridge16 : (q11EdgeS004G037082Y ^ 2) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := hBridge15.trans hBridge14
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1300891642362359708512888883433315842279366841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (1352051091668474660293611383433315842279366841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082F03U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (1352051091668474660293611383433315842279366841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082F03LogArgument = N3.frac (1352051091668474660293611383433315842279366841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1352051091668474660293611383433315842279366841 : Int) * 48318126169862809623498142125536946025000000 = (1352051091668474660293611383433315842279366841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082F03U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082F03AtanArgument_exact : q11EdgeS004G037082F03U / q11EdgeS004G037082Y = q11EdgeS004G037082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G037082F03U = N3.frac (36067875490003007779221) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36067875490003007779221 : Int) * 1390224818795331529 * (2384194466950000000000 : Int) = (12022625163334335926407 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082F03U / q11EdgeS004G037082Y) = N3.frac (12022625163334335926407) (2384194466950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082F03AtanArgument = N3.frac (12022625163334335926407) (2384194466950000000000) := rfl
  have hInt10 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12022625163334335926407 : Int) * 2384194466950000000000 = (12022625163334335926407 : Int) * 2384194466950000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082F03U / q11EdgeS004G037082Y) = q11EdgeS004G037082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082F03LogK : Int := 5
def q11EdgeS004G037082F03LogDown : Rat := ((30045738947 : Rat) / 34359738368)
def q11EdgeS004G037082F03LogUp : Rat := ((961463646305 : Rat) / 1099511627776)
def q11EdgeS004G037082F03LogY : Rat := ((-4313999421 : Rat) / 64405477315)
theorem q11EdgeS004G037082F03LogK_exact : logRed q11EdgeS004G037082F03LogArgument = q11EdgeS004G037082F03LogK := by
  have hBridge1 : q11EdgeS004G037082F03LogArgument = N3.frac (1352051091668474660293611383433315842279366841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7304239683933607510213293043938552511674761 : Int) * 1352051091668474660293611383433315842279366841 + (-204389243153852805637299344955903978088800464 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082F03LogArgument.num = (1352051091668474660293611383433315842279366841 : Int) ∧ q11EdgeS004G037082F03LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (7304239683933607510213293043938552511674761) (-204389243153852805637299344955903978088800464) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1352051091668474660293611383433315842279366841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1352051091668474660293611383433315842279366841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1352051091668474660293611383433315842279366841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 48318126169862809623498142125536946025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (48318126169862809623498142125536946025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 48318126169862809623498142125536946025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (773090018717804953975970274008591136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1352051091668474660293611383433315842279366841 : Int) * 1 * (773090018717804953975970274008591136400000000 : Int) = (1352051091668474660293611383433315842279366841 : Int) * 48318126169862809623498142125536946025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082F03LogArgument / pow2z (4 : Int)) = N3.frac (1352051091668474660293611383433315842279366841) (773090018717804953975970274008591136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (773090018717804953975970274008591136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773090018717804953975970274008591136399999999 rfl
  have hInt41 : (4 : Int) * 773090018717804953975970274008591136400000000 < (1352051091668474660293611383433315842279366841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963793200134204164976953054265582981238100522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G037082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 145 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G037082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1352051091668474660293611383433315842279366841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G037082F03LogArgument (4) he hBridge42
theorem q11EdgeS004G037082F03LogDown_exact : rdn (q11EdgeS004G037082F03LogArgument / pow2z q11EdgeS004G037082F03LogK) = q11EdgeS004G037082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogArgument = N3.frac (1352051091668474660293611383433315842279366841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1546180037435609907951940548017182272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1352051091668474660293611383433315842279366841 : Int) * 1 * (1546180037435609907951940548017182272800000000 : Int) = (1352051091668474660293611383433315842279366841 : Int) * 48318126169862809623498142125536946025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F03LogArgument / pow2z q11EdgeS004G037082F03LogK) = N3.frac (1352051091668474660293611383433315842279366841) (1546180037435609907951940548017182272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1546180037435609907951940548017182272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (961463646304 : Int) * 1546180037435609907951940548017182272800000000 ≤ (1352051091668474660293611383433315842279366841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1425641768814722203100316043637077755348975616 rfl
  have hInt18 : (1352051091668474660293611383433315842279366841 : Int) * 1099511627776 < ((961463646304 : Int)+1) * 1546180037435609907951940548017182272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120538268620887704851624504380104517451024383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082F03LogArgument / pow2z q11EdgeS004G037082F03LogK)) = N3.frac (961463646304) 1099511627776 := root129_rdn_cert (961463646304 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F03LogDown = N3.frac (30045738947) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (961463646304 : Int) * 34359738368 = (30045738947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082F03LogArgument / pow2z q11EdgeS004G037082F03LogK)) = q11EdgeS004G037082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F03LogUp_exact : rup (q11EdgeS004G037082F03LogArgument / pow2z q11EdgeS004G037082F03LogK) = q11EdgeS004G037082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogArgument = N3.frac (1352051091668474660293611383433315842279366841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1546180037435609907951940548017182272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1352051091668474660293611383433315842279366841 : Int) * 1 * (1546180037435609907951940548017182272800000000 : Int) = (1352051091668474660293611383433315842279366841 : Int) * 48318126169862809623498142125536946025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F03LogArgument / pow2z q11EdgeS004G037082F03LogK) = N3.frac (1352051091668474660293611383433315842279366841) (1546180037435609907951940548017182272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1546180037435609907951940548017182272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((961463646305 : Int)-1) * 1546180037435609907951940548017182272800000000 < (1352051091668474660293611383433315842279366841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425641768814722203100316043637077755348975615 rfl
  have hInt18 : (1352051091668474660293611383433315842279366841 : Int) * 1099511627776 ≤ (961463646305 : Int) * 1546180037435609907951940548017182272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120538268620887704851624504380104517451024384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082F03LogArgument / pow2z q11EdgeS004G037082F03LogK)) = N3.frac (961463646305) 1099511627776 := root129_rup_cert (961463646305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F03LogUp = N3.frac (961463646305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (961463646305 : Int) * 1099511627776 = (961463646305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082F03LogArgument / pow2z q11EdgeS004G037082F03LogK)) = q11EdgeS004G037082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F03LogY_exact : logCoordinate q11EdgeS004G037082F03LogDown = q11EdgeS004G037082F03LogY := by
  have hBridge1 : q11EdgeS004G037082F03LogDown = N3.frac (30045738947) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30045738947 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-4313999421 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082F03LogDown - (1 : Rat)) = N3.frac (-4313999421) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((30045738947 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (64405477315 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082F03LogDown + (1 : Rat)) = N3.frac (64405477315) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4313999421 : Int) * 34359738368 * (64405477315 : Int) = (-4313999421 : Int) * 34359738368 * (64405477315 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082F03LogDown - (1 : Rat)) / (q11EdgeS004G037082F03LogDown + (1 : Rat))) = N3.frac (-4313999421) (64405477315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082F03LogDown = ((q11EdgeS004G037082F03LogDown - (1 : Rat)) / (q11EdgeS004G037082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082F03LogDown = N3.frac (-4313999421) (64405477315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt23 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4313999421 : Int) * 64405477315 = (-4313999421 : Int) * 64405477315 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082F03LogDown = q11EdgeS004G037082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082F03LogH0 : Rat := ((94704261289101015287150853206119783263663947276014815407934583557786484413920159629729153538665750901971182332 : Rat) / 94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125)
def q11EdgeS004G037082F03LogH1 : Rat := ((22858326160885158770028154657763478423449341323612286122827206581156426539978759452999181 : Rat) / 68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375)
def q11EdgeS004G037082F03LogH2 : Rat := ((1102686237504831152340617149700754068382241553810225467921497583072 : Rat) / 5495757284510414759975835408720231285052813441696751365138851453125)
def q11EdgeS004G037082F03LogH3 : Rat := ((189933817895127945099819858113176450203499367 : Rat) / 1324896454427265686524789320921187795292748125)
def q11EdgeS004G037082F03LogH4 : Rat := ((45796215908942270718644 : Rat) / 410658485309124981313275)
def q11EdgeS004G037082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F03LogP1 : Rat := ((18610591004388335241 : Rat) / 4148065508172979609225)
def q11EdgeS004G037082F03LogP2 : Rat := ((346354097532620024701532348187402528081 : Rat) / 17206447460094359565257004167807633705100625)
def q11EdgeS004G037082F03LogP3 : Rat := ((6445854451873618330197263206845364712733766857230344402521 : Rat) / 71373471227407983895790070243119886818867707035022745001803265625)
def q11EdgeS004G037082F03LogP4 : Rat := ((119961160877635664682917952658535707526872813275656763014719435907149993542561 : Rat) / 296061834196987637403895070948321636295499157933780760857349541760223313308141375390625)
def q11EdgeS004G037082F03LogP5 : Rat := ((2232548101505308192257529779571878654041273321689663193873247621976161207792230984086742869692201 : Rat) / 1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625)
def q11EdgeS004G037082F03LogP6 : Rat := ((41549039614738944606117642486582110011294871899282717415012595993415535814924658112417651103487812636766756471155441 : Rat) / 5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625)
theorem q11EdgeS004G037082F03LogH6_exact : hsum (q11EdgeS004G037082F03LogY ^ 2) 6 0 = q11EdgeS004G037082F03LogH6 := by
  have hBridge1 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt2 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge6 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge8 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082F03LogH5_exact : hsum (q11EdgeS004G037082F03LogY ^ 2) 5 1 = q11EdgeS004G037082F03LogH5 := by
  have hBridge1 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt2 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge6 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge8 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18610591004388335241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4148065508172979609225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH6)) = q11EdgeS004G037082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 5 0 q11EdgeS004G037082F03LogH6 q11EdgeS004G037082F03LogH5 q11EdgeS004G037082F03LogH6_exact hBridge32
theorem q11EdgeS004G037082F03LogH4_exact : hsum (q11EdgeS004G037082F03LogY ^ 2) 4 2 = q11EdgeS004G037082F03LogH4 := by
  have hBridge1 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt2 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge6 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge8 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogH4 = N3.frac (45796215908942270718644) (410658485309124981313275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45628720589902775701475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18610591004388335241 : Int) * (1 : Int) * (45628720589902775701475 : Int) = (18610591004388335241 : Int) * 4148065508172979609225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH5) = N3.frac (18610591004388335241) (45628720589902775701475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45628720589902775701475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (410658485309124981313275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45628720589902775701475 + (18610591004388335241 : Int) * 9) * (410658485309124981313275 : Int) = (45796215908942270718644 : Int) * 9 * 45628720589902775701475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH5)) = N3.frac (45796215908942270718644) (410658485309124981313275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (410658485309124981313275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (410658485309124981313275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45796215908942270718644 : Int) * 410658485309124981313275 = (45796215908942270718644 : Int) * 410658485309124981313275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH5)) = q11EdgeS004G037082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 4 1 q11EdgeS004G037082F03LogH5 q11EdgeS004G037082F03LogH4 q11EdgeS004G037082F03LogH5_exact hBridge32
theorem q11EdgeS004G037082F03LogH3_exact : hsum (q11EdgeS004G037082F03LogY ^ 2) 3 3 = q11EdgeS004G037082F03LogH3 := by
  have hBridge1 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt2 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge6 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge8 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogH3 = N3.frac (189933817895127945099819858113176450203499367) (1324896454427265686524789320921187795292748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F03LogH4 = N3.frac (45796215908942270718644) (410658485309124981313275) := rfl
  have hInt19 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (410658485309124981313275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189270922061037955217827045845883970756106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18610591004388335241 : Int) * (45796215908942270718644 : Int) * (189270922061037955217827045845883970756106875 : Int) = (94699404869998554570401752470354206770356 : Int) * 4148065508172979609225 * 410658485309124981313275 := rfl
  have hBridge23 : ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH4) = N3.frac (94699404869998554570401752470354206770356) (189270922061037955217827045845883970756106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189270922061037955217827045845883970756106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1324896454427265686524789320921187795292748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189270922061037955217827045845883970756106875 + (94699404869998554570401752470354206770356 : Int) * 7) * (1324896454427265686524789320921187795292748125 : Int) = (189933817895127945099819858113176450203499367 : Int) * 7 * 189270922061037955217827045845883970756106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH4)) = N3.frac (189933817895127945099819858113176450203499367) (1324896454427265686524789320921187795292748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1324896454427265686524789320921187795292748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1324896454427265686524789320921187795292748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189933817895127945099819858113176450203499367 : Int) * 1324896454427265686524789320921187795292748125 = (189933817895127945099819858113176450203499367 : Int) * 1324896454427265686524789320921187795292748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH4)) = q11EdgeS004G037082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 3 2 q11EdgeS004G037082F03LogH4 q11EdgeS004G037082F03LogH3 q11EdgeS004G037082F03LogH4_exact hBridge32
theorem q11EdgeS004G037082F03LogH2_exact : hsum (q11EdgeS004G037082F03LogY ^ 2) 2 4 = q11EdgeS004G037082F03LogH2 := by
  have hBridge1 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt2 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge6 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge8 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogH2 = N3.frac (1102686237504831152340617149700754068382241553810225467921497583072) (5495757284510414759975835408720231285052813441696751365138851453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F03LogH3 = N3.frac (189933817895127945099819858113176450203499367) (1324896454427265686524789320921187795292748125) := rfl
  have hInt19 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1324896454427265686524789320921187795292748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5495757284510414759975835408720231285052813441696751365138851453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18610591004388335241 : Int) * (189933817895127945099819858113176450203499367 : Int) * (5495757284510414759975835408720231285052813441696751365138851453125 : Int) = (3534780602748200345450067956707811371678865470875194893727292447 : Int) * 4148065508172979609225 * 1324896454427265686524789320921187795292748125 := rfl
  have hBridge23 : ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH3) = N3.frac (3534780602748200345450067956707811371678865470875194893727292447) (5495757284510414759975835408720231285052813441696751365138851453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5495757284510414759975835408720231285052813441696751365138851453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5495757284510414759975835408720231285052813441696751365138851453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5495757284510414759975835408720231285052813441696751365138851453125 + (3534780602748200345450067956707811371678865470875194893727292447 : Int) * 5) * (5495757284510414759975835408720231285052813441696751365138851453125 : Int) = (1102686237504831152340617149700754068382241553810225467921497583072 : Int) * 5 * 5495757284510414759975835408720231285052813441696751365138851453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH3)) = N3.frac (1102686237504831152340617149700754068382241553810225467921497583072) (5495757284510414759975835408720231285052813441696751365138851453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5495757284510414759975835408720231285052813441696751365138851453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5495757284510414759975835408720231285052813441696751365138851453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1102686237504831152340617149700754068382241553810225467921497583072 : Int) * 5495757284510414759975835408720231285052813441696751365138851453125 = (1102686237504831152340617149700754068382241553810225467921497583072 : Int) * 5495757284510414759975835408720231285052813441696751365138851453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH3)) = q11EdgeS004G037082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 2 3 q11EdgeS004G037082F03LogH3 q11EdgeS004G037082F03LogH2 q11EdgeS004G037082F03LogH3_exact hBridge32
theorem q11EdgeS004G037082F03LogH1_exact : hsum (q11EdgeS004G037082F03LogY ^ 2) 1 5 = q11EdgeS004G037082F03LogH1 := by
  have hBridge1 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt2 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge6 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge8 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogH1 = N3.frac (22858326160885158770028154657763478423449341323612286122827206581156426539978759452999181) (68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F03LogH2 = N3.frac (1102686237504831152340617149700754068382241553810225467921497583072) (5495757284510414759975835408720231285052813441696751365138851453125) := rfl
  have hInt19 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5495757284510414759975835408720231285052813441696751365138851453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22796761233168048080099920463020765994753435160901118586015914715537195124726885905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18610591004388335241 : Int) * (1102686237504831152340617149700754068382241553810225467921497583072 : Int) * (22796761233168048080099920463020765994753435160901118586015914715537195124726885905078125 : Int) = (20521642572370229976078064914237476231968720903722512270430621873077138417291182640352 : Int) * 4148065508172979609225 * 5495757284510414759975835408720231285052813441696751365138851453125 := rfl
  have hBridge23 : ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH2) = N3.frac (20521642572370229976078064914237476231968720903722512270430621873077138417291182640352) (22796761233168048080099920463020765994753435160901118586015914715537195124726885905078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22796761233168048080099920463020765994753435160901118586015914715537195124726885905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22796761233168048080099920463020765994753435160901118586015914715537195124726885905078125 + (20521642572370229976078064914237476231968720903722512270430621873077138417291182640352 : Int) * 3) * (68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375 : Int) = (22858326160885158770028154657763478423449341323612286122827206581156426539978759452999181 : Int) * 3 * 22796761233168048080099920463020765994753435160901118586015914715537195124726885905078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH2)) = N3.frac (22858326160885158770028154657763478423449341323612286122827206581156426539978759452999181) (68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22858326160885158770028154657763478423449341323612286122827206581156426539978759452999181 : Int) * 68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375 = (22858326160885158770028154657763478423449341323612286122827206581156426539978759452999181 : Int) * 68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH2)) = q11EdgeS004G037082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 1 4 q11EdgeS004G037082F03LogH2 q11EdgeS004G037082F03LogH1 q11EdgeS004G037082F03LogH2_exact hBridge32
theorem q11EdgeS004G037082F03LogH0_exact : hsum (q11EdgeS004G037082F03LogY ^ 2) 0 6 = q11EdgeS004G037082F03LogH0 := by
  have hBridge1 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt2 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge6 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge8 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F03LogH0 = N3.frac (94704261289101015287150853206119783263663947276014815407934583557786484413920159629729153538665750901971182332) (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F03LogH1 = N3.frac (22858326160885158770028154657763478423449341323612286122827206581156426539978759452999181) (68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375) := rfl
  have hInt19 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18610591004388335241 : Int) * (22858326160885158770028154657763478423449341323612286122827206581156426539978759452999181 : Int) * (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 : Int) = (141802319741714628693713874268258612441000755733837588305186095322596148850255237995389322141676396375479207 : Int) * 4148065508172979609225 * 68390283699504144240299761389062297984260305482703355758047744146611585374180657715234375 := rfl
  have hBridge23 : ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH1) = N3.frac (141802319741714628693713874268258612441000755733837588305186095322596148850255237995389322141676396375479207) (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 + (141802319741714628693713874268258612441000755733837588305186095322596148850255237995389322141676396375479207 : Int) * 1) * (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 : Int) = (94704261289101015287150853206119783263663947276014815407934583557786484413920159629729153538665750901971182332 : Int) * 1 * 94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH1)) = N3.frac (94704261289101015287150853206119783263663947276014815407934583557786484413920159629729153538665750901971182332) (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94704261289101015287150853206119783263663947276014815407934583557786484413920159629729153538665750901971182332 : Int) * 94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 = (94704261289101015287150853206119783263663947276014815407934583557786484413920159629729153538665750901971182332 : Int) * 94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F03LogY ^ 2) * q11EdgeS004G037082F03LogH1)) = q11EdgeS004G037082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 0 5 q11EdgeS004G037082F03LogH1 q11EdgeS004G037082F03LogH0 q11EdgeS004G037082F03LogH1_exact hBridge32
theorem q11EdgeS004G037082F03LogP0_exact : (q11EdgeS004G037082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F03LogP0 := by
  have hBridge1 : q11EdgeS004G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082F03LogP1_exact : (q11EdgeS004G037082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F03LogP1 := by
  have hBridge1 : q11EdgeS004G037082F03LogP1 = N3.frac (18610591004388335241) (4148065508172979609225) := rfl
  have hBridge2 : q11EdgeS004G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt4 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge8 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge10 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18610591004388335241 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 1 * 4148065508172979609225 := rfl
  have hBridge15 : (q11EdgeS004G037082F03LogP0 * (q11EdgeS004G037082F03LogY ^ 2)) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18610591004388335241 : Int) * 4148065508172979609225 = (18610591004388335241 : Int) * 4148065508172979609225 := rfl
  have hBridge19 : (q11EdgeS004G037082F03LogP0 * (q11EdgeS004G037082F03LogY ^ 2)) = q11EdgeS004G037082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 0 q11EdgeS004G037082F03LogP0 q11EdgeS004G037082F03LogP1 q11EdgeS004G037082F03LogP0_exact hBridge19
theorem q11EdgeS004G037082F03LogP2_exact : (q11EdgeS004G037082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F03LogP2 := by
  have hBridge1 : q11EdgeS004G037082F03LogP2 = N3.frac (346354097532620024701532348187402528081) (17206447460094359565257004167807633705100625) := rfl
  have hBridge2 : q11EdgeS004G037082F03LogP1 = N3.frac (18610591004388335241) (4148065508172979609225) := rfl
  have hBridge3 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt4 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge8 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge10 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge9.trans hBridge8
  have hInt11 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17206447460094359565257004167807633705100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18610591004388335241 : Int) * (18610591004388335241 : Int) * (17206447460094359565257004167807633705100625 : Int) = (346354097532620024701532348187402528081 : Int) * 4148065508172979609225 * 4148065508172979609225 := rfl
  have hBridge15 : (q11EdgeS004G037082F03LogP1 * (q11EdgeS004G037082F03LogY ^ 2)) = N3.frac (346354097532620024701532348187402528081) (17206447460094359565257004167807633705100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17206447460094359565257004167807633705100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17206447460094359565257004167807633705100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346354097532620024701532348187402528081 : Int) * 17206447460094359565257004167807633705100625 = (346354097532620024701532348187402528081 : Int) * 17206447460094359565257004167807633705100625 := rfl
  have hBridge19 : (q11EdgeS004G037082F03LogP1 * (q11EdgeS004G037082F03LogY ^ 2)) = q11EdgeS004G037082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 1 q11EdgeS004G037082F03LogP1 q11EdgeS004G037082F03LogP2 q11EdgeS004G037082F03LogP1_exact hBridge19
theorem q11EdgeS004G037082F03LogP3_exact : (q11EdgeS004G037082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F03LogP3 := by
  have hBridge1 : q11EdgeS004G037082F03LogP3 = N3.frac (6445854451873618330197263206845364712733766857230344402521) (71373471227407983895790070243119886818867707035022745001803265625) := rfl
  have hBridge2 : q11EdgeS004G037082F03LogP2 = N3.frac (346354097532620024701532348187402528081) (17206447460094359565257004167807633705100625) := rfl
  have hBridge3 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt4 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge8 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge10 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge9.trans hBridge8
  have hInt11 : (17206447460094359565257004167807633705100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71373471227407983895790070243119886818867707035022745001803265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346354097532620024701532348187402528081 : Int) * (18610591004388335241 : Int) * (71373471227407983895790070243119886818867707035022745001803265625 : Int) = (6445854451873618330197263206845364712733766857230344402521 : Int) * 17206447460094359565257004167807633705100625 * 4148065508172979609225 := rfl
  have hBridge15 : (q11EdgeS004G037082F03LogP2 * (q11EdgeS004G037082F03LogY ^ 2)) = N3.frac (6445854451873618330197263206845364712733766857230344402521) (71373471227407983895790070243119886818867707035022745001803265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71373471227407983895790070243119886818867707035022745001803265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71373471227407983895790070243119886818867707035022745001803265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6445854451873618330197263206845364712733766857230344402521 : Int) * 71373471227407983895790070243119886818867707035022745001803265625 = (6445854451873618330197263206845364712733766857230344402521 : Int) * 71373471227407983895790070243119886818867707035022745001803265625 := rfl
  have hBridge19 : (q11EdgeS004G037082F03LogP2 * (q11EdgeS004G037082F03LogY ^ 2)) = q11EdgeS004G037082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 2 q11EdgeS004G037082F03LogP2 q11EdgeS004G037082F03LogP3 q11EdgeS004G037082F03LogP2_exact hBridge19
theorem q11EdgeS004G037082F03LogP4_exact : (q11EdgeS004G037082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F03LogP4 := by
  have hBridge1 : q11EdgeS004G037082F03LogP4 = N3.frac (119961160877635664682917952658535707526872813275656763014719435907149993542561) (296061834196987637403895070948321636295499157933780760857349541760223313308141375390625) := rfl
  have hBridge2 : q11EdgeS004G037082F03LogP3 = N3.frac (6445854451873618330197263206845364712733766857230344402521) (71373471227407983895790070243119886818867707035022745001803265625) := rfl
  have hBridge3 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt4 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge8 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge10 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge9.trans hBridge8
  have hInt11 : (71373471227407983895790070243119886818867707035022745001803265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (296061834196987637403895070948321636295499157933780760857349541760223313308141375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6445854451873618330197263206845364712733766857230344402521 : Int) * (18610591004388335241 : Int) * (296061834196987637403895070948321636295499157933780760857349541760223313308141375390625 : Int) = (119961160877635664682917952658535707526872813275656763014719435907149993542561 : Int) * 71373471227407983895790070243119886818867707035022745001803265625 * 4148065508172979609225 := rfl
  have hBridge15 : (q11EdgeS004G037082F03LogP3 * (q11EdgeS004G037082F03LogY ^ 2)) = N3.frac (119961160877635664682917952658535707526872813275656763014719435907149993542561) (296061834196987637403895070948321636295499157933780760857349541760223313308141375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (296061834196987637403895070948321636295499157933780760857349541760223313308141375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (296061834196987637403895070948321636295499157933780760857349541760223313308141375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119961160877635664682917952658535707526872813275656763014719435907149993542561 : Int) * 296061834196987637403895070948321636295499157933780760857349541760223313308141375390625 = (119961160877635664682917952658535707526872813275656763014719435907149993542561 : Int) * 296061834196987637403895070948321636295499157933780760857349541760223313308141375390625 := rfl
  have hBridge19 : (q11EdgeS004G037082F03LogP3 * (q11EdgeS004G037082F03LogY ^ 2)) = q11EdgeS004G037082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 3 q11EdgeS004G037082F03LogP3 q11EdgeS004G037082F03LogP4 q11EdgeS004G037082F03LogP3_exact hBridge19
theorem q11EdgeS004G037082F03LogP5_exact : (q11EdgeS004G037082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F03LogP5 := by
  have hBridge1 : q11EdgeS004G037082F03LogP5 = N3.frac (2232548101505308192257529779571878654041273321689663193873247621976161207792230984086742869692201) (1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625) := rfl
  have hBridge2 : q11EdgeS004G037082F03LogP4 = N3.frac (119961160877635664682917952658535707526872813275656763014719435907149993542561) (296061834196987637403895070948321636295499157933780760857349541760223313308141375390625) := rfl
  have hBridge3 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt4 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge8 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge10 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge9.trans hBridge8
  have hInt11 : (296061834196987637403895070948321636295499157933780760857349541760223313308141375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119961160877635664682917952658535707526872813275656763014719435907149993542561 : Int) * (18610591004388335241 : Int) * (1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625 : Int) = (2232548101505308192257529779571878654041273321689663193873247621976161207792230984086742869692201 : Int) * 296061834196987637403895070948321636295499157933780760857349541760223313308141375390625 * 4148065508172979609225 := rfl
  have hBridge15 : (q11EdgeS004G037082F03LogP4 * (q11EdgeS004G037082F03LogY ^ 2)) = N3.frac (2232548101505308192257529779571878654041273321689663193873247621976161207792230984086742869692201) (1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2232548101505308192257529779571878654041273321689663193873247621976161207792230984086742869692201 : Int) * 1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625 = (2232548101505308192257529779571878654041273321689663193873247621976161207792230984086742869692201 : Int) * 1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625 := rfl
  have hBridge19 : (q11EdgeS004G037082F03LogP4 * (q11EdgeS004G037082F03LogY ^ 2)) = q11EdgeS004G037082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 4 q11EdgeS004G037082F03LogP4 q11EdgeS004G037082F03LogP5 q11EdgeS004G037082F03LogP4_exact hBridge19
theorem q11EdgeS004G037082F03LogP6_exact : (q11EdgeS004G037082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F03LogP6 := by
  have hBridge1 : q11EdgeS004G037082F03LogP6 = N3.frac (41549039614738944606117642486582110011294871899282717415012595993415535814924658112417651103487812636766756471155441) (5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625) := rfl
  have hBridge2 : q11EdgeS004G037082F03LogP5 = N3.frac (2232548101505308192257529779571878654041273321689663193873247621976161207792230984086742869692201) (1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625) := rfl
  have hBridge3 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hInt4 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge8 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge10 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge9.trans hBridge8
  have hInt11 : (1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2232548101505308192257529779571878654041273321689663193873247621976161207792230984086742869692201 : Int) * (18610591004388335241 : Int) * (5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625 : Int) = (41549039614738944606117642486582110011294871899282717415012595993415535814924658112417651103487812636766756471155441 : Int) * 1228083882718951956603339471842227592873025279484168543112070096915115432013894862230308626188624344228515625 * 4148065508172979609225 := rfl
  have hBridge15 : (q11EdgeS004G037082F03LogP5 * (q11EdgeS004G037082F03LogY ^ 2)) = N3.frac (41549039614738944606117642486582110011294871899282717415012595993415535814924658112417651103487812636766756471155441) (5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41549039614738944606117642486582110011294871899282717415012595993415535814924658112417651103487812636766756471155441 : Int) * 5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625 = (41549039614738944606117642486582110011294871899282717415012595993415535814924658112417651103487812636766756471155441 : Int) * 5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625 := rfl
  have hBridge19 : (q11EdgeS004G037082F03LogP5 * (q11EdgeS004G037082F03LogY ^ 2)) = q11EdgeS004G037082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03LogY ^ 2) 5 q11EdgeS004G037082F03LogP5 q11EdgeS004G037082F03LogP6 q11EdgeS004G037082F03LogP5_exact hBridge19
def q11EdgeS004G037082F03LogPositive : QI := ⟨((3663101352665 : Rat) / 1099511627776), ((3663101352667 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082F03LogPositive_exact : logPos q11EdgeS004G037082F03LogArgument q11EdgeS004G037082F03LogK = q11EdgeS004G037082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082F03LogArgument q11EdgeS004G037082F03LogK q11EdgeS004G037082F03LogDown q11EdgeS004G037082F03LogUp q11EdgeS004G037082F03LogY q11EdgeS004G037082F03LogH0 q11EdgeS004G037082F03LogP6 q11EdgeS004G037082F03LogPositive
    q11EdgeS004G037082F03LogDown_exact q11EdgeS004G037082F03LogUp_exact q11EdgeS004G037082F03LogY_exact q11EdgeS004G037082F03LogH0_exact q11EdgeS004G037082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F03LogDown = N3.frac (30045738947) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G037082F03LogUp = N3.frac (961463646305) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082F03LogY = N3.frac (-4313999421) (64405477315) := rfl
  have hBridge7 : q11EdgeS004G037082F03LogH0 = N3.frac (94704261289101015287150853206119783263663947276014815407934583557786484413920159629729153538665750901971182332) (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125) := rfl
  have hBridge8 : q11EdgeS004G037082F03LogP6 = N3.frac (41549039614738944606117642486582110011294871899282717415012595993415535814924658112417651103487812636766756471155441) (5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (30045738947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30045738946 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (64405477315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64405477314 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4313999421 : Int) * 1 < (0 : Int) * 64405477315 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4313999420 rfl
  have hBridge16 : q11EdgeS004G037082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082F03LogY) = N3.frac (4313999421) (64405477315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4313999421) (64405477315))
  have hInt18 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4313999421 : Int) * (94704261289101015287150853206119783263663947276014815407934583557786484413920159629729153538665750901971182332 : Int) * (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 : Int) = (-408554128367414493559280929470856738656091758887302440857251672274167013803277092982879142752624150503633908338933429772 : Int) * 64405477315 * 94562458969359300658457139331851524651222946520280977819629397462463888265069904391733764216524074505595703125 := rfl
  have hBridge22 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0) = N3.frac (-408554128367414493559280929470856738656091758887302440857251672274167013803277092982879142752624150503633908338933429772) (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-408554128367414493559280929470856738656091758887302440857251672274167013803277092982879142752624150503633908338933429772 : Int) * (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 : Int) = (-817108256734828987118561858941713477312183517774604881714503344548334027606554185965758285505248301007267816677866859544 : Int) * 1 * 6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) = N3.frac (-817108256734828987118561858941713477312183517774604881714503344548334027606554185965758285505248301007267816677866859544) (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328092604628068507139392429840182147174835703808599872279812294438003708474621851841620628517356150926664951717667806077172887641727294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4313999421 : Int) * (41549039614738944606117642486582110011294871899282717415012595993415535814924658112417651103487812636766756471155441 : Int) * (328092604628068507139392429840182147174835703808599872279812294438003708474621851841620628517356150926664951717667806077172887641727294921875 : Int) = (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661 : Int) * 64405477315 * 5094172395049635339223670340718476316051749205309027873630506831653370978120540800181485752526732142372679374306533016914306640625 := rfl
  have hBridge32 : ((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) = N3.frac (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661) (328092604628068507139392429840182147174835703808599872279812294438003708474621851841620628517356150926664951717667806077172887641727294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (64405477315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4313999421 : Int) * (-4313999421 : Int) * (4148065508172979609225 : Int) = (18610591004388335241 : Int) * 64405477315 * 64405477315 := rfl
  have hBridge37 : (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) = N3.frac (18610591004388335241) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082F03LogY ^ 2) = (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogY) := pow_two q11EdgeS004G037082F03LogY
  have hBridge39 : (q11EdgeS004G037082F03LogY ^ 2) = N3.frac (18610591004388335241) (4148065508172979609225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4148065508172979609225 - (18610591004388335241 : Int) * 1) * (4148065508172979609225 : Int) = (4129454917168591273984 : Int) * 1 * 4148065508172979609225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2)) = N3.frac (4129454917168591273984) (4148065508172979609225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (328092604628068507139392429840182147174835703808599872279812294438003708474621851841620628517356150926664951717667806077172887641727294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4148065508172979609225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (326620593816217354814113468045203383713764579128710756370989557393439181458553310564779640847206516517549880184340776764718029209600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4129454917168591273984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661 : Int) * 4148065508172979609225 * (326620593816217354814113468045203383713764579128710756370989557393439181458553310564779640847206516517549880184340776764718029209600000000000 : Int) = (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661 : Int) * 328092604628068507139392429840182147174835703808599872279812294438003708474621851841620628517356150926664951717667806077172887641727294921875 * (4129454917168591273984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))) = N3.frac (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661) (326620593816217354814113468045203383713764579128710756370989557393439181458553310564779640847206516517549880184340776764718029209600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (326620593816217354814113468045203383713764579128710756370989557393439181458553310564779640847206516517549880184340776764718029209600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661 : Int) * (163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000 : Int) = (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661 : Int) * 1 * 326620593816217354814113468045203383713764579128710756370989557393439181458553310564779640847206516517549880184340776764718029209600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2)))) = N3.frac (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661) (163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G037082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G037082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G037082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((961463646305 : Int) * 34359738368 - (30045738947 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS004G037082F03LogUp - q11EdgeS004G037082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (961463646304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (30045738947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (961463646304 : Int) = (1 : Int) * 1099511627776 * (30045738947 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082F03LogUp - q11EdgeS004G037082F03LogDown) / q11EdgeS004G037082F03LogDown) = N3.frac (1) (961463646304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51326093313977012899360687835674817440734433863083118858298359018969014229201234517322514990275309738472124028967836348741404590080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-817108256734828987118561858941713477312183517774604881714503344548334027606554185965758285505248301007267816677866859544 : Int) * 163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000 - (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661 : Int) * 6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375) * (51326093313977012899360687835674817440734433863083118858298359018969014229201234517322514990275309738472124028967836348741404590080000000000 : Int) = (-6886146344148413982340209439220825986740003425826495529120887700509747683291282138529719821741069448836849442800606566093500246062673671941 : Int) * 6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 * 163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) = N3.frac (-6886146344148413982340209439220825986740003425826495529120887700509747683291282138529719821741069448836849442800606566093500246062673671941) (51326093313977012899360687835674817440734433863083118858298359018969014229201234517322514990275309738472124028967836348741404590080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51326093313977012899360687835674817440734433863083118858298359018969014229201234517322514990275309738472124028967836348741404590080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (501231380019306766595319217145261889069672205694171082600569912294619279582043305833227685451907321664766836220389026843177779200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6886146344148413982340209439220825986740003425826495529120887700509747683291282138529719821741069448836849442800606566093500246062673671941 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 51326093313977012899360687835674817440734433863083118858298359018969014229201234517322514990275309738472124028967836348741404590080000000000) * (501231380019306766595319217145261889069672205694171082600569912294619279582043305833227685451907321664766836220389026843177779200000000000000000000 : Int) = (1669888066450690599678130669290627858415272118104213938750026817149572832161738778095721653819793983481027805090500957072387543314330983970865705507 : Int) * 51326093313977012899360687835674817440734433863083118858298359018969014229201234517322514990275309738472124028967836348741404590080000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) + ((q11EdgeS004G037082F03LogK : Rat) * L2.lo)) = N3.frac (1669888066450690599678130669290627858415272118104213938750026817149572832161738778095721653819793983481027805090500957072387543314330983970865705507) (501231380019306766595319217145261889069672205694171082600569912294619279582043305833227685451907321664766836220389026843177779200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-817108256734828987118561858941713477312183517774604881714503344548334027606554185965758285505248301007267816677866859544 : Int) * 163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000 + (179242532841089870096942582745000222857684380833774813243670955823301541317989738255592699770626434795568270728612575674999661 : Int) * 6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375) * (1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000 : Int) = (-241015122045190546046184826395586776799079729899024474462852726471949808154166762214631197986695807669894776716455727311316479135528728525393 : Int) * 6090340306001688718642525850137357627872502769119414704388159319975836519662654434191027824766900028721513898178662109375 * 163310296908108677407056734022601691856882289564355378185494778696719590729276655282389820423603258258774940092170388382359014604800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) = N3.frac (-241015122045190546046184826395586776799079729899024474462852726471949808154166762214631197986695807669894776716455727311316479135528728525393) (1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (961463646304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-241015122045190546046184826395586776799079729899024474462852726471949808154166762214631197986695807669894776716455727311316479135528728525393 : Int) * 961463646304 + (1 : Int) * 1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000) * (1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000 : Int) = (-241015122043322130872199977426490934367567262176198150359207203266663475870671489545903086433310104189609072827408558533867420012328728525393 : Int) * 1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000 * 961463646304 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) + ((q11EdgeS004G037082F03LogUp - q11EdgeS004G037082F03LogDown) / q11EdgeS004G037082F03LogDown)) = N3.frac (-241015122043322130872199977426490934367567262176198150359207203266663475870671489545903086433310104189609072827408558533867420012328728525393) (1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3508619660135147366167234520016833223487705439859197578203989386062334957074303140832593798163351251653367853542723187902244454400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-241015122043322130872199977426490934367567262176198150359207203266663475870671489545903086433310104189609072827408558533867420012328728525393 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000) * (3508619660135147366167234520016833223487705439859197578203989386062334957074303140832593798163351251653367853542723187902244454400000000000000000000 : Int) = (11689216465158491147978729957058191790988391112079052817758297861018137244750776130519576351773201522180108889137238829357567706139641538877254754571 : Int) * 1796413265989195451477624074248618610425705185207909160040442565663915498022043208106288024659635840846524341013874272205949160652800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) + ((q11EdgeS004G037082F03LogUp - q11EdgeS004G037082F03LogDown) / q11EdgeS004G037082F03LogDown)) + ((q11EdgeS004G037082F03LogK : Rat) * L2.hi)) = N3.frac (11689216465158491147978729957058191790988391112079052817758297861018137244750776130519576351773201522180108889137238829357567706139641538877254754571) (3508619660135147366167234520016833223487705439859197578203989386062334957074303140832593798163351251653367853542723187902244454400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (501231380019306766595319217145261889069672205694171082600569912294619279582043305833227685451907321664766836220389026843177779200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3663101352665 : Int) * 501231380019306766595319217145261889069672205694171082600569912294619279582043305833227685451907321664766836220389026843177779200000000000000000000 ≤ (1669888066450690599678130669290627858415272118104213938750026817149572832161738778095721653819793983481027805090500957072387543314330983970865705507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48805560541772878288886180439271248279379019915256861458840115049199368223549651003599151771479357833606024179209397655064646238316021896217362432 rfl
  have hInt115 : (1669888066450690599678130669290627858415272118104213938750026817149572832161738778095721653819793983481027805090500957072387543314330983970865705507 : Int) * 1099511627776 < ((3663101352665 : Int)+1) * 501231380019306766595319217145261889069672205694171082600569912294619279582043305833227685451907321664766836220389026843177779200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452425819477533888306433036705990640790293185778914221141729797245419911358493654829628533680427963831160812041179629188113132961683978103782637567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) + ((q11EdgeS004G037082F03LogK : Rat) * L2.lo))) = N3.frac (3663101352665) 1099511627776 := root129_rdn_cert (3663101352665 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3508619660135147366167234520016833223487705439859197578203989386062334957074303140832593798163351251653367853542723187902244454400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3663101352667 : Int)-1) * 3508619660135147366167234520016833223487705439859197578203989386062334957074303140832593798163351251653367853542723187902244454400000000000000000000 < (11689216465158491147978729957058191790988391112079052817758297861018137244750776130519576351773201522180108889137238829357567706139641538877254754571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 853878565736293068076002417303800592577057945320721536665029982040693653739387658573833267996539677382299699096617031690542141675962660595586564095 rfl
  have hInt119 : (11689216465158491147978729957058191790988391112079052817758297861018137244750776130519576351773201522180108889137238829357567706139641538877254754571 : Int) * 1099511627776 ≤ (3663101352667 : Int) * 3508619660135147366167234520016833223487705439859197578203989386062334957074303140832593798163351251653367853542723187902244454400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2654741094398854298091232102713032630910647494538476041538959404021641303334915482258760530166811574271068154446106156211702312724037339404413435904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) + ((q11EdgeS004G037082F03LogUp - q11EdgeS004G037082F03LogDown) / q11EdgeS004G037082F03LogDown)) + ((q11EdgeS004G037082F03LogK : Rat) * L2.hi))) = N3.frac (3663101352667) 1099511627776 := root129_rup_cert (3663101352667 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082F03LogPositive.lo = N3.frac (3663101352665) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G037082F03LogPositive.hi = N3.frac (3663101352667) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3663101352665 : Int) * 1099511627776 = (3663101352665 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) + ((q11EdgeS004G037082F03LogK : Rat) * L2.lo))) = q11EdgeS004G037082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3663101352667 : Int) * 1099511627776 = (3663101352667 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082F03LogY * q11EdgeS004G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F03LogY) * q11EdgeS004G037082F03LogP6) / ((1 : Rat) - (q11EdgeS004G037082F03LogY ^ 2))))) + ((q11EdgeS004G037082F03LogUp - q11EdgeS004G037082F03LogDown) / q11EdgeS004G037082F03LogDown)) + ((q11EdgeS004G037082F03LogK : Rat) * L2.hi))) = q11EdgeS004G037082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082F03LogValue : QI := ⟨((3663101352665 : Rat) / 1099511627776), ((3663101352667 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082F03LogValue_exact : logI q11EdgeS004G037082F03LogArgument = q11EdgeS004G037082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082F03LogArgument q11EdgeS004G037082F03LogK q11EdgeS004G037082F03LogPositive q11EdgeS004G037082F03LogValue q11EdgeS004G037082F03LogK_exact q11EdgeS004G037082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F03LogArgument = N3.frac (1352051091668474660293611383433315842279366841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (1352051091668474660293611383433315842279366841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352051091668474660293611383433315842279366840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F03LogPositive.lo = N3.frac (3663101352665) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082F03LogPositive.hi = N3.frac (3663101352667) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G037082F03LogValue.lo = N3.frac (3663101352665) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082F03LogValue.hi = N3.frac (3663101352667) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3663101352665 : Int) * 1099511627776 = (3663101352665 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082F03LogPositive.lo = q11EdgeS004G037082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3663101352667 : Int) * 1099511627776 = (3663101352667 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G037082F03LogPositive.hi = q11EdgeS004G037082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082F03AtanMagnitude : Rat := ((12022625163334335926407 : Rat) / 2384194466950000000000)
def q11EdgeS004G037082F03AtanReduced : Rat := ((2384194466950000000000 : Rat) / 12022625163334335926407)
def q11EdgeS004G037082F03AtanRatio : Rat := ((-2485847295534335926407 : Rat) / 50474695120287343705628)
def q11EdgeS004G037082F03AtanDown : Rat := ((-1692195713 : Rat) / 34359738368)
def q11EdgeS004G037082F03AtanUp : Rat := ((-54150262815 : Rat) / 1099511627776)
def q11EdgeS004G037082F03AtanIndex : Nat := 1
theorem q11EdgeS004G037082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082F03AtanArgument = q11EdgeS004G037082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082F03AtanArgument = N3.frac (12022625163334335926407) (2384194466950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt5 : (0 : Int) * 2384194466950000000000 ≤ (12022625163334335926407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12022625163334335926407 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082F03AtanMagnitude = N3.frac (12022625163334335926407) (2384194466950000000000) := rfl
  have hInt8 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12022625163334335926407 : Int) * 2384194466950000000000 = (12022625163334335926407 : Int) * 2384194466950000000000 := rfl
  have hBridge11 : q11EdgeS004G037082F03AtanArgument = q11EdgeS004G037082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082F03AtanMagnitude = q11EdgeS004G037082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G037082F03AtanMagnitude = N3.frac (12022625163334335926407) (2384194466950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt5 : (1 : Int) * 2384194466950000000000 < (12022625163334335926407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9638430696384335926406 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2384194466950000000000 * (12022625163334335926407 : Int) = (2384194466950000000000 : Int) * 1 * (12022625163334335926407 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082F03AtanMagnitude) = N3.frac (2384194466950000000000) (12022625163334335926407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082F03AtanReduced = N3.frac (2384194466950000000000) (12022625163334335926407) := rfl
  have hInt14 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2384194466950000000000 : Int) * 12022625163334335926407 = (2384194466950000000000 : Int) * 12022625163334335926407 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082F03AtanMagnitude) = q11EdgeS004G037082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082F03AtanIndex_exact : atIdx q11EdgeS004G037082F03AtanReduced = q11EdgeS004G037082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G037082F03AtanReduced = N3.frac (2384194466950000000000) (12022625163334335926407) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12022625163334335926407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12022625163334335926406 rfl
  have hInt12 : (1 : Int) * 12022625163334335926407 ≤ (2384194466950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7050930572265664073593 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12022625163334335926407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12022625163334335926406 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2384194466950000000000 : Int) * 8 < (3 : Int) * 12022625163334335926407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16994319754403007779220 rfl
  have hBridge25 : q11EdgeS004G037082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G037082F03AtanIndex]
theorem q11EdgeS004G037082F03AtanRatio_exact : (q11EdgeS004G037082F03AtanReduced - (q11EdgeS004G037082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082F03AtanReduced * ((q11EdgeS004G037082F03AtanIndex : Rat) / 4)) = q11EdgeS004G037082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G037082F03AtanReduced = N3.frac (2384194466950000000000) (12022625163334335926407) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G037082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G037082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48090500653337343705628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2384194466950000000000 : Int) * 4 - (1 : Int) * 12022625163334335926407) * (48090500653337343705628 : Int) = (-2485847295534335926407 : Int) * 12022625163334335926407 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082F03AtanReduced - ((q11EdgeS004G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2485847295534335926407) (48090500653337343705628) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2384194466950000000000 : Int) * (1 : Int) * (12022625163334335926407 : Int) = (596048616737500000000 : Int) * 12022625163334335926407 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082F03AtanReduced * ((q11EdgeS004G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (596048616737500000000) (12022625163334335926407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12022625163334335926407 + (596048616737500000000 : Int) * 1) * (12022625163334335926407 : Int) = (12618673780071835926407 : Int) * 1 * 12022625163334335926407 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082F03AtanReduced * ((q11EdgeS004G037082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12618673780071835926407) (12022625163334335926407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48090500653337343705628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12022625163334335926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50474695120287343705628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12618673780071835926407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2485847295534335926407 : Int) * 12022625163334335926407 * (50474695120287343705628 : Int) = (-2485847295534335926407 : Int) * 48090500653337343705628 * (12618673780071835926407 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082F03AtanReduced - ((q11EdgeS004G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F03AtanReduced * ((q11EdgeS004G037082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2485847295534335926407) (50474695120287343705628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082F03AtanRatio = N3.frac (-2485847295534335926407) (50474695120287343705628) := rfl
  have hInt35 : (50474695120287343705628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50474695120287343705628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2485847295534335926407 : Int) * 50474695120287343705628 = (-2485847295534335926407 : Int) * 50474695120287343705628 := rfl
  have hBridge38 : ((q11EdgeS004G037082F03AtanReduced - ((q11EdgeS004G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F03AtanReduced * ((q11EdgeS004G037082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082F03AtanDown_exact : rdn q11EdgeS004G037082F03AtanRatio = q11EdgeS004G037082F03AtanDown := by
  have hBridge1 : q11EdgeS004G037082F03AtanRatio = N3.frac (-2485847295534335926407) (50474695120287343705628) := rfl
  have hInt2 : 0 < (50474695120287343705628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-54150262816 : Int) * 50474695120287343705628 ≤ (-2485847295534335926407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5507364955322025247616 rfl
  have hInt4 : (-2485847295534335926407 : Int) * 1099511627776 < ((-54150262816 : Int)+1) * 50474695120287343705628 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44967330164965318458011 rfl
  have hBridge5 : (rdn q11EdgeS004G037082F03AtanRatio) = N3.frac (-54150262816) 1099511627776 := root129_rdn_cert (-54150262816 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54150262816 : Int) * 34359738368 = (-1692195713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082F03AtanRatio) = q11EdgeS004G037082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082F03AtanUp_exact : rup q11EdgeS004G037082F03AtanRatio = q11EdgeS004G037082F03AtanUp := by
  have hBridge1 : q11EdgeS004G037082F03AtanRatio = N3.frac (-2485847295534335926407) (50474695120287343705628) := rfl
  have hInt2 : 0 < (50474695120287343705628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-54150262815 : Int)-1) * 50474695120287343705628 < (-2485847295534335926407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5507364955322025247615 rfl
  have hInt4 : (-2485847295534335926407 : Int) * 1099511627776 ≤ (-54150262815 : Int) * 50474695120287343705628 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44967330164965318458012 rfl
  have hBridge5 : (rup q11EdgeS004G037082F03AtanRatio) = N3.frac (-54150262815) 1099511627776 := root129_rup_cert (-54150262815 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F03AtanUp = N3.frac (-54150262815) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54150262815 : Int) * 1099511627776 = (-54150262815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082F03AtanRatio) = q11EdgeS004G037082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082F03AtanH0 : Rat := ((7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS004G037082F03AtanH1 : Rat := ((2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS004G037082F03AtanH2 : Rat := ((1138362747126181283141831752453354332954676228610195928653845641157 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS004G037082F03AtanH3 : Rat := ((137726067052441286405870048259381089809633855 : Rat) / (693 * 2 ^ 140))
def q11EdgeS004G037082F03AtanH4 : Rat := ((12960736090911664132343 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G037082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F03AtanP1 : Rat := ((2863526331095578369 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G037082F03AtanP2 : Rat := ((8199783048877703913620203502620700161 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G037082F03AtanP3 : Rat := ((23480294669732487045438780483861538352908013038026417409 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G037082F03AtanP4 : Rat := ((67236442048662133648902766142183103159714982412881844817473596333865425921 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G037082F03AtanP5 : Rat := ((192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G037082F03AtanP6 : Rat := ((551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G037082F03AtanH6_exact : hsum (-q11EdgeS004G037082F03AtanDown ^ 2) 6 0 = q11EdgeS004G037082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge8 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (-2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082F03AtanH5_exact : hsum (-q11EdgeS004G037082F03AtanDown ^ 2) 5 1 = q11EdgeS004G037082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge8 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (-2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2863526331095578369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH6)) = q11EdgeS004G037082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F03AtanDown ^ 2) 5 0 q11EdgeS004G037082F03AtanH6 q11EdgeS004G037082F03AtanH5 q11EdgeS004G037082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_25bbe049fc9b95b9 : q11EdgeS004G037082F03AtanH4 = N3.frac (12960736090911664132343) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanH4_exact : hsum (-q11EdgeS004G037082F03AtanDown ^ 2) 4 2 = q11EdgeS004G037082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge8 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (-2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F03AtanH4 = N3.frac (12960736090911664132343) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_25bbe049fc9b95b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2863526331095578369 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2863526331095578369 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH5) = N3.frac (-2863526331095578369) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2863526331095578369 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12960736090911664132343 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH5)) = N3.frac (12960736090911664132343) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12960736090911664132343 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12960736090911664132343 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH5)) = q11EdgeS004G037082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F03AtanDown ^ 2) 4 1 q11EdgeS004G037082F03AtanH5 q11EdgeS004G037082F03AtanH4 q11EdgeS004G037082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ee84218ef53d050 : q11EdgeS004G037082F03AtanH3 = N3.frac (137726067052441286405870048259381089809633855) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanH3_exact : hsum (-q11EdgeS004G037082F03AtanDown ^ 2) 3 3 = q11EdgeS004G037082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge8 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (-2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F03AtanH3 = N3.frac (137726067052441286405870048259381089809633855) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4ee84218ef53d050
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F03AtanH4 = N3.frac (12960736090911664132343) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_25bbe049fc9b95b9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2863526331095578369 : Int) * (12960736090911664132343 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-37113409066706326054601221804378144088567 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH4) = N3.frac (-37113409066706326054601221804378144088567) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-37113409066706326054601221804378144088567 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137726067052441286405870048259381089809633855 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH4)) = N3.frac (137726067052441286405870048259381089809633855) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137726067052441286405870048259381089809633855 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137726067052441286405870048259381089809633855 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH4)) = q11EdgeS004G037082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F03AtanDown ^ 2) 3 2 q11EdgeS004G037082F03AtanH4 q11EdgeS004G037082F03AtanH3 q11EdgeS004G037082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d951d64cdf94f529 : q11EdgeS004G037082F03AtanH2 = N3.frac (1138362747126181283141831752453354332954676228610195928653845641157) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanH2_exact : hsum (-q11EdgeS004G037082F03AtanDown ^ 2) 2 4 = q11EdgeS004G037082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge8 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (-2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F03AtanH2 = N3.frac (1138362747126181283141831752453354332954676228610195928653845641157) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d951d64cdf94f529
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F03AtanH3 = N3.frac (137726067052441286405870048259381089809633855) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4ee84218ef53d050
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2863526331095578369 : Int) * (137726067052441286405870048259381089809633855 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-394382219482900814312378211777913399671945254774983329348082495 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH3) = N3.frac (-394382219482900814312378211777913399671945254774983329348082495) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-394382219482900814312378211777913399671945254774983329348082495 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138362747126181283141831752453354332954676228610195928653845641157 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH3)) = N3.frac (1138362747126181283141831752453354332954676228610195928653845641157) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138362747126181283141831752453354332954676228610195928653845641157 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138362747126181283141831752453354332954676228610195928653845641157 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH3)) = q11EdgeS004G037082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F03AtanDown ^ 2) 2 3 q11EdgeS004G037082F03AtanH3 q11EdgeS004G037082F03AtanH2 q11EdgeS004G037082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e1dfe3c2155e75b : q11EdgeS004G037082F03AtanH1 = N3.frac (2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanH1_exact : hsum (-q11EdgeS004G037082F03AtanDown ^ 2) 1 5 = q11EdgeS004G037082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge8 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (-2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F03AtanH1 = N3.frac (2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_6e1dfe3c2155e75b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F03AtanH2 = N3.frac (1138362747126181283141831752453354332954676228610195928653845641157) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d951d64cdf94f529
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2863526331095578369 : Int) * (1138362747126181283141831752453354332954676228610195928653845641157 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-3259731700734117538456681474963077456260559765927962481622918041493821736926545332933 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH2) = N3.frac (-3259731700734117538456681474963077456260559765927962481622918041493821736926545332933) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-3259731700734117538456681474963077456260559765927962481622918041493821736926545332933 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH2)) = N3.frac (2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH2)) = q11EdgeS004G037082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F03AtanDown ^ 2) 1 4 q11EdgeS004G037082F03AtanH2 q11EdgeS004G037082F03AtanH1 q11EdgeS004G037082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_40bdf125fc561ac9 : q11EdgeS004G037082F03AtanH0 = N3.frac (7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanH0_exact : hsum (-q11EdgeS004G037082F03AtanDown ^ 2) 0 6 = q11EdgeS004G037082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge8 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (-2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F03AtanH0 = N3.frac (7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_40bdf125fc561ac9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F03AtanH1 = N3.frac (2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_6e1dfe3c2155e75b
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2863526331095578369 : Int) * (2240522838819982959373521820906201259715719339339293184564220415206940627675089270060347 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-6415796144382035691779046854232688065809456721193364035044295099626291464343267620266394887858625497834043 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH1) = N3.frac (-6415796144382035691779046854232688065809456721193364035044295099626291464343267620266394887858625497834043) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-6415796144382035691779046854232688065809456721193364035044295099626291464343267620266394887858625497834043 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH1)) = N3.frac (7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F03AtanDown ^ 2)) * q11EdgeS004G037082F03AtanH1)) = q11EdgeS004G037082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F03AtanDown ^ 2) 0 5 q11EdgeS004G037082F03AtanH1 q11EdgeS004G037082F03AtanH0 q11EdgeS004G037082F03AtanH1_exact hBridge33
theorem q11EdgeS004G037082F03AtanP0_exact : (q11EdgeS004G037082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_198e602d4dc30812 : q11EdgeS004G037082F03AtanP1 = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanP1_exact : (q11EdgeS004G037082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G037082F03AtanP1 = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_198e602d4dc30812
  have hBridge2 : q11EdgeS004G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge10 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2863526331095578369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F03AtanP0 * (q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2863526331095578369 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2863526331095578369 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F03AtanP0 * (q11EdgeS004G037082F03AtanDown ^ 2)) = q11EdgeS004G037082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03AtanDown ^ 2) 0 q11EdgeS004G037082F03AtanP0 q11EdgeS004G037082F03AtanP1 q11EdgeS004G037082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b27f24a36072ad87 : q11EdgeS004G037082F03AtanP2 = N3.frac (8199783048877703913620203502620700161) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanP2_exact : (q11EdgeS004G037082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G037082F03AtanP2 = N3.frac (8199783048877703913620203502620700161) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b27f24a36072ad87
  have hBridge2 : q11EdgeS004G037082F03AtanP1 = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_198e602d4dc30812
  have hBridge3 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge10 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2863526331095578369 : Int) * (2863526331095578369 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (8199783048877703913620203502620700161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F03AtanP1 * (q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (8199783048877703913620203502620700161) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8199783048877703913620203502620700161 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (8199783048877703913620203502620700161 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F03AtanP1 * (q11EdgeS004G037082F03AtanDown ^ 2)) = q11EdgeS004G037082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03AtanDown ^ 2) 1 q11EdgeS004G037082F03AtanP1 q11EdgeS004G037082F03AtanP2 q11EdgeS004G037082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cecca4e88898a23e : q11EdgeS004G037082F03AtanP3 = N3.frac (23480294669732487045438780483861538352908013038026417409) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanP3_exact : (q11EdgeS004G037082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G037082F03AtanP3 = N3.frac (23480294669732487045438780483861538352908013038026417409) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_cecca4e88898a23e
  have hBridge2 : q11EdgeS004G037082F03AtanP2 = N3.frac (8199783048877703913620203502620700161) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b27f24a36072ad87
  have hBridge3 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge10 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8199783048877703913620203502620700161 : Int) * (2863526331095578369 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (23480294669732487045438780483861538352908013038026417409 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F03AtanP2 * (q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (23480294669732487045438780483861538352908013038026417409) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23480294669732487045438780483861538352908013038026417409 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (23480294669732487045438780483861538352908013038026417409 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F03AtanP2 * (q11EdgeS004G037082F03AtanDown ^ 2)) = q11EdgeS004G037082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03AtanDown ^ 2) 2 q11EdgeS004G037082F03AtanP2 q11EdgeS004G037082F03AtanP3 q11EdgeS004G037082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a393510cd776666a : q11EdgeS004G037082F03AtanP4 = N3.frac (67236442048662133648902766142183103159714982412881844817473596333865425921) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanP4_exact : (q11EdgeS004G037082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G037082F03AtanP4 = N3.frac (67236442048662133648902766142183103159714982412881844817473596333865425921) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a393510cd776666a
  have hBridge2 : q11EdgeS004G037082F03AtanP3 = N3.frac (23480294669732487045438780483861538352908013038026417409) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_cecca4e88898a23e
  have hBridge3 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge10 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23480294669732487045438780483861538352908013038026417409 : Int) * (2863526331095578369 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (67236442048662133648902766142183103159714982412881844817473596333865425921 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F03AtanP3 * (q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (67236442048662133648902766142183103159714982412881844817473596333865425921) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67236442048662133648902766142183103159714982412881844817473596333865425921 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (67236442048662133648902766142183103159714982412881844817473596333865425921 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F03AtanP3 * (q11EdgeS004G037082F03AtanDown ^ 2)) = q11EdgeS004G037082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03AtanDown ^ 2) 3 q11EdgeS004G037082F03AtanP3 q11EdgeS004G037082F03AtanP4 q11EdgeS004G037082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0c4c6d77526a5fe7 : q11EdgeS004G037082F03AtanP5 = N3.frac (192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanP5_exact : (q11EdgeS004G037082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G037082F03AtanP5 = N3.frac (192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0c4c6d77526a5fe7
  have hBridge2 : q11EdgeS004G037082F03AtanP4 = N3.frac (67236442048662133648902766142183103159714982412881844817473596333865425921) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a393510cd776666a
  have hBridge3 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge10 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67236442048662133648902766142183103159714982412881844817473596333865425921 : Int) * (2863526331095578369 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F03AtanP4 * (q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F03AtanP4 * (q11EdgeS004G037082F03AtanDown ^ 2)) = q11EdgeS004G037082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03AtanDown ^ 2) 4 q11EdgeS004G037082F03AtanP4 q11EdgeS004G037082F03AtanP5 q11EdgeS004G037082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cad26cb86f37fa73 : q11EdgeS004G037082F03AtanP6 = N3.frac (551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanP6_exact : (q11EdgeS004G037082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G037082F03AtanP6 = N3.frac (551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_cad26cb86f37fa73
  have hBridge2 : q11EdgeS004G037082F03AtanP5 = N3.frac (192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0c4c6d77526a5fe7
  have hBridge3 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1692195713 : Int) * (-1692195713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2863526331095578369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F03AtanDown ^ 2) = (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanDown) := pow_two q11EdgeS004G037082F03AtanDown
  have hBridge10 : (q11EdgeS004G037082F03AtanDown ^ 2) = N3.frac (2863526331095578369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192533322215525952494648325473098750748591433693853380750578463316653943173468662726019502849 : Int) * (2863526331095578369 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F03AtanP5 * (q11EdgeS004G037082F03AtanDown ^ 2)) = N3.frac (551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F03AtanP5 * (q11EdgeS004G037082F03AtanDown ^ 2)) = q11EdgeS004G037082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F03AtanDown ^ 2) 5 q11EdgeS004G037082F03AtanP5 q11EdgeS004G037082F03AtanP6 q11EdgeS004G037082F03AtanP5_exact hBridge19
def q11EdgeS004G037082F03AtanSeries : QI := ⟨((-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669 : Rat) / (3465 * 2 ^ 455)), ((-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219 : Rat) / (3465 * 2 ^ 455))⟩
def q11EdgeS004G037082F03AtanShifted : QI := ⟨((6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939 : Rat) / (330448150634765625 * 2 ^ 455)), ((6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213 : Rat) / (330448150634765625 * 2 ^ 455))⟩
def q11EdgeS004G037082F03AtanPositive : QI := ⟨((42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547 : Rat) / (330448150634765625 * 2 ^ 455)), ((42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381 : Rat) / (330448150634765625 * 2 ^ 455))⟩
def q11EdgeS004G037082F03AtanValue : QI := ⟨((47245577607 : Rat) / 34359738368), ((755929241713 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_210c204e3867285f : q11EdgeS004G037082F03AtanSeries.lo = N3.frac (-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669) (((3465 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e991aa3b762302d : q11EdgeS004G037082F03AtanSeries.hi = N3.frac (-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219) (((3465 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanSeries_exact : atser q11EdgeS004G037082F03AtanRatio = q11EdgeS004G037082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082F03AtanRatio q11EdgeS004G037082F03AtanDown q11EdgeS004G037082F03AtanUp q11EdgeS004G037082F03AtanH0 q11EdgeS004G037082F03AtanP6 q11EdgeS004G037082F03AtanSeries
    q11EdgeS004G037082F03AtanDown_exact q11EdgeS004G037082F03AtanUp_exact q11EdgeS004G037082F03AtanH0_exact q11EdgeS004G037082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F03AtanDown = N3.frac (-1692195713) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G037082F03AtanUp = N3.frac (-54150262815) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082F03AtanH0 = N3.frac (7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_40bdf125fc561ac9
  have hBridge7 : q11EdgeS004G037082F03AtanP6 = N3.frac (551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_cad26cb86f37fa73
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1692195713 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692195712 rfl
  have hBridge11 : q11EdgeS004G037082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1692195713 : Int) * (7940556908261215752039715355367498561794288230746900729715701033376061474182256592342347891638726878413938117 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-13436976358992163579769677330093152605801960131956260202861480997468641143435674786227709730585642168429938321034692421 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanH0) = N3.frac (-13436976358992163579769677330093152605801960131956260202861480997468641143435674786227709730585642168429938321034692421) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G037082F03AtanDown) = N3.frac (1692195713) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1692195713) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1692195713 : Int) * (551324237777467842897792053593886273109097463515877646912480124646032442422537330745253904083605054963498273281 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (932948511640023731747001210257040594364761909060742061537826553123721741526337005669581751586789667594361149529010644353 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G037082F03AtanDown) * q11EdgeS004G037082F03AtanP6) = N3.frac (932948511640023731747001210257040594364761909060742061537826553123721741526337005669581751586789667594361149529010644353) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (932948511640023731747001210257040594364761909060742061537826553123721741526337005669581751586789667594361149529010644353 : Int) * 1 * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (71765270126155671672846246942849276489597069927749389349063581009517057040487461974583211660522282122643165348385434181 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G037082F03AtanDown) * q11EdgeS004G037082F03AtanP6) / (13 : Rat)) = N3.frac (71765270126155671672846246942849276489597069927749389349063581009517057040487461974583211660522282122643165348385434181) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-13436976358992163579769677330093152605801960131956260202861480997468641143435674786227709730585642168429938321034692421 : Int) * ((1 * 2 ^ 455 : Nat) : Int) - (71765270126155671672846246942849276489597069927749389349063581009517057040487461974583211660522282122643165348385434181 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanH0) - (((-q11EdgeS004G037082F03AtanDown) * q11EdgeS004G037082F03AtanP6) / (13 : Rat))) = N3.frac (-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-13436976358992163579769677330093152605801960131956260202861480997468641143435674786227709730585642168429938321034692421 : Int) * ((1 * 2 ^ 455 : Nat) : Int) + (71765270126155671672846246942849276489597069927749389349063581009517057040487461974583211660522282122643165348385434181 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (-15863581697204098443060663415646933450472744764654638248664740853840438589139052950967424064321404896321958762134099841068968933917014712339 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanH0) + (((-q11EdgeS004G037082F03AtanDown) * q11EdgeS004G037082F03AtanP6) / (13 : Rat))) = N3.frac (-15863581697204098443060663415646933450472744764654638248664740853840438589139052950967424064321404896321958762134099841068968933917014712339) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-54150262815 : Int) * 34359738368 - (-1692195713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS004G037082F03AtanUp - q11EdgeS004G037082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-15863581697204098443060663415646933450472744764654638248664740853840438589139052950967424064321404896321958762134099841068968933917014712339 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 455 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanH0) + (((-q11EdgeS004G037082F03AtanDown) * q11EdgeS004G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F03AtanUp - q11EdgeS004G037082F03AtanDown)) = N3.frac (-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G037082F03AtanSeries.lo = N3.frac (-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_210c204e3867285f
  have hBridge53 : q11EdgeS004G037082F03AtanSeries.hi = N3.frac (-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1e991aa3b762302d
  have hInt54 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) = (-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanH0) - (((-q11EdgeS004G037082F03AtanDown) * q11EdgeS004G037082F03AtanP6) / (13 : Rat))) = q11EdgeS004G037082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) = (-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G037082F03AtanDown * q11EdgeS004G037082F03AtanH0) + (((-q11EdgeS004G037082F03AtanDown) * q11EdgeS004G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F03AtanUp - q11EdgeS004G037082F03AtanDown)) = q11EdgeS004G037082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_60b4f47f58196e47 : q11EdgeS004G037082F03AtanShifted.lo = N3.frac (6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49b47a88c1b18465 : q11EdgeS004G037082F03AtanShifted.hi = N3.frac (6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanShifted_exact : atanS q11EdgeS004G037082F03AtanReduced = q11EdgeS004G037082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082F03AtanReduced q11EdgeS004G037082F03AtanRatio q11EdgeS004G037082F03AtanIndex q11EdgeS004G037082F03AtanSeries q11EdgeS004G037082F03AtanShifted
    q11EdgeS004G037082F03AtanIndex_exact q11EdgeS004G037082F03AtanRatio_exact q11EdgeS004G037082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082F03AtanSeries.lo = N3.frac (-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_210c204e3867285f
  have hBridge9 : q11EdgeS004G037082F03AtanSeries.hi = N3.frac (-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1e991aa3b762302d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) + (-15863581697204098940393985389905738143297236078600124321572435453143706778149669346920629354899516380183615569553514950986104798228073586669 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) = (6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G037082F03AtanSeries.lo) = N3.frac (6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) + (-15863581696910906899782812357039779973054050153069944203676422847463311155458948494438295256221016977707736238998496186711630574041911091219 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) = (6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G037082F03AtanSeries.hi) = N3.frac (6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082F03AtanShifted.lo = N3.frac (6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_60b4f47f58196e47
  have hBridge21 : q11EdgeS004G037082F03AtanShifted.hi = N3.frac (6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_49b47a88c1b18465
  have hInt22 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) = (6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G037082F03AtanSeries.lo) = q11EdgeS004G037082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) = (6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G037082F03AtanSeries.hi) = q11EdgeS004G037082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_632f39701f2889fb : q11EdgeS004G037082F03AtanPositive.lo = N3.frac (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d132858153f7f9a7 : q11EdgeS004G037082F03AtanPositive.hi = N3.frac (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F03AtanPositive_exact : atanP q11EdgeS004G037082F03AtanMagnitude = q11EdgeS004G037082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082F03AtanMagnitude q11EdgeS004G037082F03AtanReduced q11EdgeS004G037082F03AtanShifted q11EdgeS004G037082F03AtanPositive
    q11EdgeS004G037082F03AtanReduced_exact q11EdgeS004G037082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F03AtanMagnitude = N3.frac (12022625163334335926407) (2384194466950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt7 : (1 : Int) * 2384194466950000000000 < (12022625163334335926407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9638430696384335926406 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082F03AtanShifted.lo = N3.frac (6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_60b4f47f58196e47
  have hBridge24 : q11EdgeS004G037082F03AtanShifted.hi = N3.frac (6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_49b47a88c1b18465
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) - (6018598573999665327076327840580448597523191301370926274731663776830882257113239469399599573179472114583783837033162833807969025668226126502020432233413213 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) = (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F03AtanShifted.hi) = N3.frac (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) - (6018598573971704355124279724386187684967872648638157676170465862872859735628596113194276509061410295852176033671255294681621196674258608084265063711851939 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) = (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F03AtanShifted.lo) = N3.frac (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082F03AtanPositive.lo = N3.frac (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_632f39701f2889fb
  have hBridge46 : q11EdgeS004G037082F03AtanPositive.hi = N3.frac (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d132858153f7f9a7
  have hInt47 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) = (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F03AtanShifted.hi) = q11EdgeS004G037082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) = (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F03AtanShifted.lo) = q11EdgeS004G037082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082F03AtanValue_exact : atanI q11EdgeS004G037082F03AtanArgument = q11EdgeS004G037082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082F03AtanArgument q11EdgeS004G037082F03AtanMagnitude q11EdgeS004G037082F03AtanPositive q11EdgeS004G037082F03AtanValue
    q11EdgeS004G037082F03AtanMagnitude_exact q11EdgeS004G037082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F03AtanArgument = N3.frac (12022625163334335926407) (2384194466950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt7 : (0 : Int) * 2384194466950000000000 ≤ (12022625163334335926407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12022625163334335926407 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F03AtanPositive.lo = N3.frac (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_632f39701f2889fb
  have hBridge10 : q11EdgeS004G037082F03AtanPositive.hi = N3.frac (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d132858153f7f9a7
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1511858483424 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) ≤ (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7223651463148797392637202233468022700511866239072485830000740891625489887986908952401885981379833296897994293987106369820708942296794760549606425175785472 rfl
  have hInt13 : (42272960850988660185267901662588211669769805117580774691489236964775805594655030669826921639917536908529248299578986157900165877242450619787139551372592547 : Int) * 1099511627776 < ((1511858483424 : Int)+1) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23519710105262797770368254240310489403191348052694568355489536698229431172961867955865350233502866345045879453152936434618956519655717239450393574824214527 rfl
  have hBridge14 : (rdn q11EdgeS004G037082F03AtanPositive.lo) = N3.frac (1511858483424) 1099511627776 := root129_rdn_cert (1511858483424 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1511858483426 : Int)-1) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) < (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7223703848946124290409714854783405628660969008636637890712100547902762362394076545579690949108224802200674125139178895246863583020611042115660675500998655 rfl
  have hInt17 : (42272960851016621157373666586624530558140151052682435850568950950192663387067125413981519309340342611802192284015307195236233074972118352227093247203916381 : Int) * 1099511627776 ≤ (1511858483426 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23519657719465470872595741618995106475042245283130416294778177041952158698554700362687545265774474839743199622000863909192801878931900957884339324499001344 rfl
  have hBridge18 : (rup q11EdgeS004G037082F03AtanPositive.hi) = N3.frac (1511858483426) 1099511627776 := root129_rup_cert (1511858483426 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082F03AtanValue.lo = N3.frac (47245577607) (34359738368) := rfl
  have hBridge20 : q11EdgeS004G037082F03AtanValue.hi = N3.frac (755929241713) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1511858483424 : Int) * 34359738368 = (47245577607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082F03AtanPositive.lo) = q11EdgeS004G037082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1511858483426 : Int) * 549755813888 = (755929241713 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082F03AtanPositive.hi) = q11EdgeS004G037082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082F03 : EV := ⟨⟨((1338516858819 : Rat) / 274877906944), ((5354067435285 : Rat) / 1099511627776)⟩, ⟨((3663101352665 : Rat) / 2199023255552), ((3663101352667 : Rat) / 2199023255552)⟩, ⟨((47245577607 : Rat) / 34359738368), ((755929241713 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G037082F03AtU_exact : edge q11EdgeS004G037082F03U q11EdgeS004G037082Y = q11EdgeS004G037082F03 := by
  refine q11Edge082_exact q11EdgeS004G037082F03U q11EdgeS004G037082Y q11EdgeS004G037082F03LogArgument q11EdgeS004G037082F03AtanArgument q11EdgeS004G037082F03LogValue q11EdgeS004G037082F03AtanValue q11EdgeS004G037082F03
    q11EdgeS004G037082F03LogArgument_exact q11EdgeS004G037082F03AtanArgument_exact q11EdgeS004G037082F03LogValue_exact q11EdgeS004G037082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F03U = N3.frac (36067875490003007779221) (6951124093976657645000) := rfl
  have hBridge5 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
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
  have hInt17 : 0 < (6951124093976657645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6951124093976657644999 rfl
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (36067875490003007779221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36067875490003007779221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082F03LogValue.lo = N3.frac (3663101352665) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082F03LogValue.hi = N3.frac (3663101352667) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3663101352665 : Int) * (2199023255552 : Int) = (3663101352665 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.lo) = N3.frac (3663101352665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3663101352667 : Int) * (2199023255552 : Int) = (3663101352667 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.hi) = N3.frac (3663101352667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082F03AtanValue.lo = N3.frac (47245577607) (34359738368) := rfl
  have hBridge37 : q11EdgeS004G037082F03AtanValue.hi = N3.frac (755929241713) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3663101352665 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1464078097113 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.lo) - (1 : Rat)) = N3.frac (1464078097113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36067875490003007779221 : Int) * (1464078097113 : Int) * (15285683534882496088403649495040000 : Int) = (52806186514312216084048417701488973 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.lo) - (1 : Rat))) = N3.frac (52806186514312216084048417701488973) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (373185633175842189658292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (47245577607 : Int) * (373185633175842189658292224 : Int) = (528012397117810413696796875 : Int) * 1390224818795331529 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082F03AtanValue.lo) = N3.frac (528012397117810413696796875) (373185633175842189658292224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (373185633175842189658292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((52806186514312216084048417701488973 : Int) * 373185633175842189658292224 + (528012397117810413696796875 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (74433574300257730629069217701488973 : Int) * 15285683534882496088403649495040000 * 373185633175842189658292224 := rfl
  have hBridge57 : ((q11EdgeS004G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F03AtanValue.lo)) = N3.frac (74433574300257730629069217701488973) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3663101352667 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1464078097115 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.hi) - (1 : Rat)) = N3.frac (1464078097115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3057136706976499217680729899008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36067875490003007779221 : Int) * (1464078097115 : Int) * (3057136706976499217680729899008000 : Int) = (10561237302876870367005684743409483 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.hi) - (1 : Rat))) = N3.frac (10561237302876870367005684743409483) (3057136706976499217680729899008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (755929241713 : Int) * (5970970130813475034532675584 : Int) = (8448198353896142530712578125 : Int) * 1390224818795331529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082F03AtanValue.hi) = N3.frac (8448198353896142530712578125) (5970970130813475034532675584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3057136706976499217680729899008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3057136706976499217680729899008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10561237302876870367005684743409483 : Int) * 5970970130813475034532675584 + (8448198353896142530712578125 : Int) * 3057136706976499217680729899008000) * (3057136706976499217680729899008000 : Int) = (14886714860071695342730524743409483 : Int) * 3057136706976499217680729899008000 * 5970970130813475034532675584 := rfl
  have hBridge77 : ((q11EdgeS004G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F03AtanValue.hi)) = N3.frac (14886714860071695342730524743409483) (3057136706976499217680729899008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5354067435276 : Int) * 15285683534882496088403649495040000 ≤ (74433574300257730629069217701488973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13310066231198201791788679113474048 rfl
  have hInt80 : (74433574300257730629069217701488973 : Int) * 1099511627776 < ((5354067435276 : Int)+1) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975617303684294296614970381565951 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F03AtanValue.lo))) = N3.frac (5354067435276) 1099511627776 := root129_rdn_cert (5354067435276 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3057136706976499217680729899008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5354067435285 : Int)-1) * 3057136706976499217680729899008000 < (14886714860071695342730524743409483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359217880899512017906485646327807 rfl
  have hInt84 : (14886714860071695342730524743409483 : Int) * 1099511627776 ≤ (5354067435285 : Int) * 3057136706976499217680729899008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2697918826076987199774244252680192 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F03AtanValue.hi))) = N3.frac (5354067435285) 1099511627776 := root129_rup_cert (5354067435285 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082F03.g.lo = N3.frac (1338516858819) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5354067435276 : Int) * 274877906944 = (1338516858819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F03AtanValue.lo))) = q11EdgeS004G037082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082F03.g.hi = N3.frac (5354067435285) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5354067435285 : Int) * 1099511627776 = (5354067435285 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F03AtanValue.hi))) = q11EdgeS004G037082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082F03.l.lo = N3.frac (3663101352665) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3663101352665 : Int) * 2199023255552 = (3663101352665 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.lo) = q11EdgeS004G037082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082F03.l.hi = N3.frac (3663101352667) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3663101352667 : Int) * 2199023255552 = (3663101352667 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F03LogValue.hi) = q11EdgeS004G037082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082F03.a.lo = N3.frac (47245577607) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (47245577607 : Int) * 34359738368 = (47245577607 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS004G037082F03AtanValue.lo = q11EdgeS004G037082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082F03.a.hi = N3.frac (755929241713) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (755929241713 : Int) * 549755813888 = (755929241713 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G037082F03AtanValue.hi = q11EdgeS004G037082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082F03_exact : edge (q11EdgeS004G037082X + frequencyEdge 3) q11EdgeS004G037082Y = q11EdgeS004G037082F03 := by
  rw [q11EdgeS004G037082F03U_exact]
  exact q11EdgeS004G037082F03AtU_exact

end Li2Lean.P0.Q11Data
end
