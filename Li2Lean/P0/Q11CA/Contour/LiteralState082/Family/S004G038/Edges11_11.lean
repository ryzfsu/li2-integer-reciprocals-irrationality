/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G038.Coordinates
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
def q11EdgeS004G038082F02U : Rat := ((1174904004797809385981 : Rat) / 282400206314498845000)
def q11EdgeS004G038082F02LogArgument : Rat := ((1466822404876703579285116552207380239332361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082F02AtanArgument : Rat := ((1174904004797809385981 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082F02U_exact : q11EdgeS004G038082X + frequencyEdge 2 = q11EdgeS004G038082F02U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 2 + (5 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (1174904004797809385981 : Int) * 282400206314498845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G038082X + frequencyEdge 2) = N3.frac (1174904004797809385981) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082F02U = N3.frac (1174904004797809385981) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1174904004797809385981 : Int) * 282400206314498845000 = (1174904004797809385981 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X + frequencyEdge 2) = q11EdgeS004G038082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082F02LogArgument_exact : q11EdgeS004G038082F02U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082F02LogArgument := by
  have hBridge1 : q11EdgeS004G038082F02U = N3.frac (1174904004797809385981) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1174904004797809385981 : Int) * (1174904004797809385981 : Int) * (79749876526471513328433663506334025000000 : Int) = (1380399420489930900672216552207380239332361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082F02U * q11EdgeS004G038082F02U) = N3.frac (1380399420489930900672216552207380239332361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02U ^ 2) = (q11EdgeS004G038082F02U * q11EdgeS004G038082F02U) := pow_two q11EdgeS004G038082F02U
  have hBridge8 : (q11EdgeS004G038082F02U ^ 2) = N3.frac (1380399420489930900672216552207380239332361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt10 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58795572754000000 : Int) * (58795572754000000 : Int) * (3189995061058860533137346540253361 : Int) = (3456919375470907144516000000000000 : Int) * 56480041262899769 * 56480041262899769 := rfl
  have hBridge14 : (q11EdgeS004G038082Y * q11EdgeS004G038082Y) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G038082Y ^ 2) = (q11EdgeS004G038082Y * q11EdgeS004G038082Y) := pow_two q11EdgeS004G038082Y
  have hBridge16 : (q11EdgeS004G038082Y ^ 2) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := hBridge15.trans hBridge14
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1380399420489930900672216552207380239332361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (1466822404876703579285116552207380239332361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082F02U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (1466822404876703579285116552207380239332361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082F02LogArgument = N3.frac (1466822404876703579285116552207380239332361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1466822404876703579285116552207380239332361 : Int) * 79749876526471513328433663506334025000000 = (1466822404876703579285116552207380239332361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082F02U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082F02AtanArgument_exact : q11EdgeS004G038082F02U / q11EdgeS004G038082Y = q11EdgeS004G038082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G038082F02U = N3.frac (1174904004797809385981) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1174904004797809385981 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (1174904004797809385981 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082F02U / q11EdgeS004G038082Y) = N3.frac (1174904004797809385981) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082F02AtanArgument = N3.frac (1174904004797809385981) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1174904004797809385981 : Int) * 293977863770000000000 = (1174904004797809385981 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082F02U / q11EdgeS004G038082Y) = q11EdgeS004G038082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082F02LogK : Int := 4
def q11EdgeS004G038082F02LogDown : Rat := ((1263942623087 : Rat) / 1099511627776)
def q11EdgeS004G038082F02LogUp : Rat := ((78996413943 : Rat) / 68719476736)
def q11EdgeS004G038082F02LogY : Rat := ((164430995311 : Rat) / 2363454250863)
theorem q11EdgeS004G038082F02LogK_exact : logRed q11EdgeS004G038082F02LogArgument = q11EdgeS004G038082F02LogK := by
  have hBridge1 : q11EdgeS004G038082F02LogArgument = N3.frac (1466822404876703579285116552207380239332361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23909425453635825460974344504334596858759 : Int) * 1466822404876703579285116552207380239332361 + (439760943472824478174314913585309600580159 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082F02LogArgument.num = (1466822404876703579285116552207380239332361 : Int) ∧ q11EdgeS004G038082F02LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (-23909425453635825460974344504334596858759) (439760943472824478174314913585309600580159) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1466822404876703579285116552207380239332361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1466822404876703579285116552207380239332361 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1466822404876703579285116552207380239332361 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 79749876526471513328433663506334025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (79749876526471513328433663506334025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 79749876526471513328433663506334025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2551996048847088426509877232202688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1466822404876703579285116552207380239332361 : Int) * 1 * (2551996048847088426509877232202688800000000 : Int) = (1466822404876703579285116552207380239332361 : Int) * 79749876526471513328433663506334025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082F02LogArgument / pow2z (5 : Int)) = N3.frac (1466822404876703579285116552207380239332361) (2551996048847088426509877232202688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2551996048847088426509877232202688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2551996048847088426509877232202688799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1466822404876703579285116552207380239332361 : Int) * 3 ≤ (4 : Int) * 2551996048847088426509877232202688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5807516980758242968184159272188614482002917 rfl
  have hBridge42 : (q11EdgeS004G038082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2551996048847088426509877232202688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2551996048847088426509877232202688799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1466822404876703579285116552207380239332361 : Int) * 3 < (2 : Int) * 2551996048847088426509877232202688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703524883064066115164404807783236882002916 rfl
  have hBridge46 : (q11EdgeS004G038082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G038082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1466822404876703579285116552207380239332361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G038082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G038082F02LogDown_exact : rdn (q11EdgeS004G038082F02LogArgument / pow2z q11EdgeS004G038082F02LogK) = q11EdgeS004G038082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogArgument = N3.frac (1466822404876703579285116552207380239332361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275998024423544213254938616101344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1466822404876703579285116552207380239332361 : Int) * 1 * (1275998024423544213254938616101344400000000 : Int) = (1466822404876703579285116552207380239332361 : Int) * 79749876526471513328433663506334025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F02LogArgument / pow2z q11EdgeS004G038082F02LogK) = N3.frac (1466822404876703579285116552207380239332361) (1275998024423544213254938616101344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1275998024423544213254938616101344400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1263942623087 : Int) * 1275998024423544213254938616101344400000000 ≤ (1466822404876703579285116552207380239332361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566909058057146035114598505722539783259136 rfl
  have hInt18 : (1466822404876703579285116552207380239332361 : Int) * 1099511627776 < ((1263942623087 : Int)+1) * 1275998024423544213254938616101344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 709088966366398178140340110378804616740863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082F02LogArgument / pow2z q11EdgeS004G038082F02LogK)) = N3.frac (1263942623087) 1099511627776 := root129_rdn_cert (1263942623087 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F02LogDown = N3.frac (1263942623087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263942623087 : Int) * 1099511627776 = (1263942623087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082F02LogArgument / pow2z q11EdgeS004G038082F02LogK)) = q11EdgeS004G038082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F02LogUp_exact : rup (q11EdgeS004G038082F02LogArgument / pow2z q11EdgeS004G038082F02LogK) = q11EdgeS004G038082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogArgument = N3.frac (1466822404876703579285116552207380239332361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275998024423544213254938616101344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1466822404876703579285116552207380239332361 : Int) * 1 * (1275998024423544213254938616101344400000000 : Int) = (1466822404876703579285116552207380239332361 : Int) * 79749876526471513328433663506334025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F02LogArgument / pow2z q11EdgeS004G038082F02LogK) = N3.frac (1466822404876703579285116552207380239332361) (1275998024423544213254938616101344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1275998024423544213254938616101344400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1263942623088 : Int)-1) * 1275998024423544213254938616101344400000000 < (1466822404876703579285116552207380239332361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566909058057146035114598505722539783259135 rfl
  have hInt18 : (1466822404876703579285116552207380239332361 : Int) * 1099511627776 ≤ (1263942623088 : Int) * 1275998024423544213254938616101344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 709088966366398178140340110378804616740864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082F02LogArgument / pow2z q11EdgeS004G038082F02LogK)) = N3.frac (1263942623088) 1099511627776 := root129_rup_cert (1263942623088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F02LogUp = N3.frac (78996413943) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263942623088 : Int) * 68719476736 = (78996413943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082F02LogArgument / pow2z q11EdgeS004G038082F02LogK)) = q11EdgeS004G038082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F02LogY_exact : logCoordinate q11EdgeS004G038082F02LogDown = q11EdgeS004G038082F02LogY := by
  have hBridge1 : q11EdgeS004G038082F02LogDown = N3.frac (1263942623087) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1263942623087 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (164430995311 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082F02LogDown - (1 : Rat)) = N3.frac (164430995311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1263942623087 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2363454250863 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082F02LogDown + (1 : Rat)) = N3.frac (2363454250863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164430995311 : Int) * 1099511627776 * (2363454250863 : Int) = (164430995311 : Int) * 1099511627776 * (2363454250863 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082F02LogDown - (1 : Rat)) / (q11EdgeS004G038082F02LogDown + (1 : Rat))) = N3.frac (164430995311) (2363454250863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082F02LogDown = ((q11EdgeS004G038082F02LogDown - (1 : Rat)) / (q11EdgeS004G038082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082F02LogDown = N3.frac (164430995311) (2363454250863) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt23 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164430995311 : Int) * 2363454250863 = (164430995311 : Int) * 2363454250863 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082F02LogDown = q11EdgeS004G038082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082F02LogH0 : Rat := ((63550792583820582414224769432892216610862258712556623704088050364546781449775791219783928124850150633222966163970504392601356 : Rat) / 63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905)
def q11EdgeS004G038082F02LogH1 : Rat := ((3797230353597655206920572289140378207836013018277396993091590626678129549399678835598364235993481131 : Rat) / 11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745)
def q11EdgeS004G038082F02LogH2 : Rat := ((408098093057144647749199706105213674683638419404362141272100997918485888096 : Rat) / 2033433576262164827621629136326090545653034436578241733995044191772661767105)
def q11EdgeS004G038082F02LogH3 : Rat := ((10440130033085164164098907974187029054224639027735 : Rat) / 72805734198170318554886642039815504346436653014509)
def q11EdgeS004G038082F02LogH4 : Rat := ((207705097390966076884084 : Rat) / 1861971998640794845414923)
def q11EdgeS004G038082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F02LogP1 : Rat := ((27037552218966103986721 : Rat) / 5585915995922384536244769)
def q11EdgeS004G038082F02LogP2 : Rat := ((731029229993318893502907389107514210144331841 : Rat) / 31202457513501565094951418017063787577044279863361)
def q11EdgeS004G038082F02LogP3 : Rat := ((19765240979534941627716967679019911126375616156276171710410881483361 : Rat) / 174294306536756985224711068827950618198831523135277862913860930723371008609)
def q11EdgeS004G038082F02LogP4 : Rat := ((534403735104624731723809420025178493609218157316372029473269809996705845746752900326449281 : Rat) / 973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321)
def q11EdgeS004G038082F02LogP5 : Rat := ((14448968893901820456279909521174045759093354969470642375217335895147012389505192443972385719911907450736303997601 : Rat) / 5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849)
def q11EdgeS004G038082F02LogP6 : Rat := ((390664750979087378804334906111030210746911445096245262012367073205549429245073701791935765172807767329306545344535111427988935719856321 : Rat) / 30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881)
theorem q11EdgeS004G038082F02LogH6_exact : hsum (q11EdgeS004G038082F02LogY ^ 2) 6 0 = q11EdgeS004G038082F02LogH6 := by
  have hBridge1 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt2 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge6 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge8 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082F02LogH5_exact : hsum (q11EdgeS004G038082F02LogY ^ 2) 5 1 = q11EdgeS004G038082F02LogH5 := by
  have hBridge1 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt2 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge6 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge8 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27037552218966103986721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5585915995922384536244769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH6)) = q11EdgeS004G038082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 5 0 q11EdgeS004G038082F02LogH6 q11EdgeS004G038082F02LogH5 q11EdgeS004G038082F02LogH6_exact hBridge32
theorem q11EdgeS004G038082F02LogH4_exact : hsum (q11EdgeS004G038082F02LogY ^ 2) 4 2 = q11EdgeS004G038082F02LogH4 := by
  have hBridge1 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt2 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge6 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge8 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogH4 = N3.frac (207705097390966076884084) (1861971998640794845414923) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27037552218966103986721 : Int) * (1 : Int) * (5585915995922384536244769 : Int) = (2457959292633282180611 : Int) * 5585915995922384536244769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH5) = N3.frac (2457959292633282180611) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1861971998640794845414923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5585915995922384536244769 + (2457959292633282180611 : Int) * 9) * (1861971998640794845414923 : Int) = (207705097390966076884084 : Int) * 9 * 5585915995922384536244769 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH5)) = N3.frac (207705097390966076884084) (1861971998640794845414923) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1861971998640794845414923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1861971998640794845414923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207705097390966076884084 : Int) * 1861971998640794845414923 = (207705097390966076884084 : Int) * 1861971998640794845414923 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH5)) = q11EdgeS004G038082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 4 1 q11EdgeS004G038082F02LogH5 q11EdgeS004G038082F02LogH4 q11EdgeS004G038082F02LogH5_exact hBridge32
theorem q11EdgeS004G038082F02LogH3_exact : hsum (q11EdgeS004G038082F02LogY ^ 2) 3 3 = q11EdgeS004G038082F02LogH3 := by
  have hBridge1 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt2 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge6 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge8 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogH3 = N3.frac (10440130033085164164098907974187029054224639027735) (72805734198170318554886642039815504346436653014509) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F02LogH4 = N3.frac (207705097390966076884084) (1861971998640794845414923) := rfl
  have hInt19 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1861971998640794845414923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10400819171167188364983806005687929192348093287787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27037552218966103986721 : Int) * (207705097390966076884084 : Int) * (10400819171167188364983806005687929192348093287787 : Int) = (5615837416853685587871709785585694553792248564 : Int) * 5585915995922384536244769 * 1861971998640794845414923 := rfl
  have hBridge23 : ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH4) = N3.frac (5615837416853685587871709785585694553792248564) (10400819171167188364983806005687929192348093287787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10400819171167188364983806005687929192348093287787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72805734198170318554886642039815504346436653014509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10400819171167188364983806005687929192348093287787 + (5615837416853685587871709785585694553792248564 : Int) * 7) * (72805734198170318554886642039815504346436653014509 : Int) = (10440130033085164164098907974187029054224639027735 : Int) * 7 * 10400819171167188364983806005687929192348093287787 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH4)) = N3.frac (10440130033085164164098907974187029054224639027735) (72805734198170318554886642039815504346436653014509) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72805734198170318554886642039815504346436653014509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72805734198170318554886642039815504346436653014509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10440130033085164164098907974187029054224639027735 : Int) * 72805734198170318554886642039815504346436653014509 = (10440130033085164164098907974187029054224639027735 : Int) * 72805734198170318554886642039815504346436653014509 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH4)) = q11EdgeS004G038082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 3 2 q11EdgeS004G038082F02LogH4 q11EdgeS004G038082F02LogH3 q11EdgeS004G038082F02LogH4_exact hBridge32
theorem q11EdgeS004G038082F02LogH2_exact : hsum (q11EdgeS004G038082F02LogY ^ 2) 2 4 = q11EdgeS004G038082F02LogH2 := by
  have hBridge1 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt2 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge6 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge8 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogH2 = N3.frac (408098093057144647749199706105213674683638419404362141272100997918485888096) (2033433576262164827621629136326090545653034436578241733995044191772661767105) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F02LogH3 = N3.frac (10440130033085164164098907974187029054224639027735) (72805734198170318554886642039815504346436653014509) := rfl
  have hInt19 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72805734198170318554886642039815504346436653014509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (406686715252432965524325827265218109130606887315648346799008838354532353421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27037552218966103986721 : Int) * (10440130033085164164098907974187029054224639027735 : Int) * (406686715252432965524325827265218109130606887315648346799008838354532353421 : Int) = (282275560942336444974775767999113110606306417742758894618431912790706935 : Int) * 5585915995922384536244769 * 72805734198170318554886642039815504346436653014509 := rfl
  have hBridge23 : ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH3) = N3.frac (282275560942336444974775767999113110606306417742758894618431912790706935) (406686715252432965524325827265218109130606887315648346799008838354532353421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (406686715252432965524325827265218109130606887315648346799008838354532353421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2033433576262164827621629136326090545653034436578241733995044191772661767105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 406686715252432965524325827265218109130606887315648346799008838354532353421 + (282275560942336444974775767999113110606306417742758894618431912790706935 : Int) * 5) * (2033433576262164827621629136326090545653034436578241733995044191772661767105 : Int) = (408098093057144647749199706105213674683638419404362141272100997918485888096 : Int) * 5 * 406686715252432965524325827265218109130606887315648346799008838354532353421 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH3)) = N3.frac (408098093057144647749199706105213674683638419404362141272100997918485888096) (2033433576262164827621629136326090545653034436578241733995044191772661767105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2033433576262164827621629136326090545653034436578241733995044191772661767105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2033433576262164827621629136326090545653034436578241733995044191772661767105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (408098093057144647749199706105213674683638419404362141272100997918485888096 : Int) * 2033433576262164827621629136326090545653034436578241733995044191772661767105 = (408098093057144647749199706105213674683638419404362141272100997918485888096 : Int) * 2033433576262164827621629136326090545653034436578241733995044191772661767105 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH3)) = q11EdgeS004G038082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 2 3 q11EdgeS004G038082F02LogH3 q11EdgeS004G038082F02LogH2 q11EdgeS004G038082F02LogH3_exact hBridge32
theorem q11EdgeS004G038082F02LogH1_exact : hsum (q11EdgeS004G038082F02LogY ^ 2) 1 5 = q11EdgeS004G038082F02LogH1 := by
  have hBridge1 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt2 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge6 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge8 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogH1 = N3.frac (3797230353597655206920572289140378207836013018277396993091590626678129549399678835598364235993481131) (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F02LogH2 = N3.frac (408098093057144647749199706105213674683638419404362141272100997918485888096) (2033433576262164827621629136326090545653034436578241733995044191772661767105) := rfl
  have hInt19 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2033433576262164827621629136326090545653034436578241733995044191772661767105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27037552218966103986721 : Int) * (408098093057144647749199706105213674683638419404362141272100997918485888096 : Int) * (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 : Int) = (11033973501493036866173948316593237186711986849471855277042920988651988495432516336001523875973216 : Int) * 5585915995922384536244769 * 2033433576262164827621629136326090545653034436578241733995044191772661767105 := rfl
  have hBridge23 : ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH2) = N3.frac (11033973501493036866173948316593237186711986849471855277042920988651988495432516336001523875973216) (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 + (11033973501493036866173948316593237186711986849471855277042920988651988495432516336001523875973216 : Int) * 3) * (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 : Int) = (3797230353597655206920572289140378207836013018277396993091590626678129549399678835598364235993481131 : Int) * 3 * 11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH2)) = N3.frac (3797230353597655206920572289140378207836013018277396993091590626678129549399678835598364235993481131) (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3797230353597655206920572289140378207836013018277396993091590626678129549399678835598364235993481131 : Int) * 11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 = (3797230353597655206920572289140378207836013018277396993091590626678129549399678835598364235993481131 : Int) * 11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH2)) = q11EdgeS004G038082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 1 4 q11EdgeS004G038082F02LogH2 q11EdgeS004G038082F02LogH1 q11EdgeS004G038082F02LogH2_exact hBridge32
theorem q11EdgeS004G038082F02LogH0_exact : hsum (q11EdgeS004G038082F02LogY ^ 2) 0 6 = q11EdgeS004G038082F02LogH0 := by
  have hBridge1 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt2 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge6 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge8 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F02LogH0 = N3.frac (63550792583820582414224769432892216610862258712556623704088050364546781449775791219783928124850150633222966163970504392601356) (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F02LogH1 = N3.frac (3797230353597655206920572289140378207836013018277396993091590626678129549399678835598364235993481131) (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745) := rfl
  have hInt19 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27037552218966103986721 : Int) * (3797230353597655206920572289140378207836013018277396993091590626678129549399678835598364235993481131 : Int) * (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 : Int) = (102667813972839726202583255466680299204764855283211030908985516300397474969995642808454555341366008010949765962826188061451 : Int) * 5585915995922384536244769 * 11358589140288486510163195022471354911947903094283775413443643117068432682712738957787088136352523745 := rfl
  have hBridge23 : ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH1) = N3.frac (102667813972839726202583255466680299204764855283211030908985516300397474969995642808454555341366008010949765962826188061451) (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 + (102667813972839726202583255466680299204764855283211030908985516300397474969995642808454555341366008010949765962826188061451 : Int) * 1) * (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 : Int) = (63550792583820582414224769432892216610862258712556623704088050364546781449775791219783928124850150633222966163970504392601356 : Int) * 1 * 63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH1)) = N3.frac (63550792583820582414224769432892216610862258712556623704088050364546781449775791219783928124850150633222966163970504392601356) (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63550792583820582414224769432892216610862258712556623704088050364546781449775791219783928124850150633222966163970504392601356 : Int) * 63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 = (63550792583820582414224769432892216610862258712556623704088050364546781449775791219783928124850150633222966163970504392601356 : Int) * 63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F02LogY ^ 2) * q11EdgeS004G038082F02LogH1)) = q11EdgeS004G038082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 0 5 q11EdgeS004G038082F02LogH1 q11EdgeS004G038082F02LogH0 q11EdgeS004G038082F02LogH1_exact hBridge32
theorem q11EdgeS004G038082F02LogP0_exact : (q11EdgeS004G038082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F02LogP0 := by
  have hBridge1 : q11EdgeS004G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082F02LogP1_exact : (q11EdgeS004G038082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F02LogP1 := by
  have hBridge1 : q11EdgeS004G038082F02LogP1 = N3.frac (27037552218966103986721) (5585915995922384536244769) := rfl
  have hBridge2 : q11EdgeS004G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt4 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge8 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge10 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27037552218966103986721 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 1 * 5585915995922384536244769 := rfl
  have hBridge15 : (q11EdgeS004G038082F02LogP0 * (q11EdgeS004G038082F02LogY ^ 2)) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27037552218966103986721 : Int) * 5585915995922384536244769 = (27037552218966103986721 : Int) * 5585915995922384536244769 := rfl
  have hBridge19 : (q11EdgeS004G038082F02LogP0 * (q11EdgeS004G038082F02LogY ^ 2)) = q11EdgeS004G038082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 0 q11EdgeS004G038082F02LogP0 q11EdgeS004G038082F02LogP1 q11EdgeS004G038082F02LogP0_exact hBridge19
theorem q11EdgeS004G038082F02LogP2_exact : (q11EdgeS004G038082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F02LogP2 := by
  have hBridge1 : q11EdgeS004G038082F02LogP2 = N3.frac (731029229993318893502907389107514210144331841) (31202457513501565094951418017063787577044279863361) := rfl
  have hBridge2 : q11EdgeS004G038082F02LogP1 = N3.frac (27037552218966103986721) (5585915995922384536244769) := rfl
  have hBridge3 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt4 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge8 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge10 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge9.trans hBridge8
  have hInt11 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31202457513501565094951418017063787577044279863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27037552218966103986721 : Int) * (27037552218966103986721 : Int) * (31202457513501565094951418017063787577044279863361 : Int) = (731029229993318893502907389107514210144331841 : Int) * 5585915995922384536244769 * 5585915995922384536244769 := rfl
  have hBridge15 : (q11EdgeS004G038082F02LogP1 * (q11EdgeS004G038082F02LogY ^ 2)) = N3.frac (731029229993318893502907389107514210144331841) (31202457513501565094951418017063787577044279863361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31202457513501565094951418017063787577044279863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31202457513501565094951418017063787577044279863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (731029229993318893502907389107514210144331841 : Int) * 31202457513501565094951418017063787577044279863361 = (731029229993318893502907389107514210144331841 : Int) * 31202457513501565094951418017063787577044279863361 := rfl
  have hBridge19 : (q11EdgeS004G038082F02LogP1 * (q11EdgeS004G038082F02LogY ^ 2)) = q11EdgeS004G038082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 1 q11EdgeS004G038082F02LogP1 q11EdgeS004G038082F02LogP2 q11EdgeS004G038082F02LogP1_exact hBridge19
theorem q11EdgeS004G038082F02LogP3_exact : (q11EdgeS004G038082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F02LogP3 := by
  have hBridge1 : q11EdgeS004G038082F02LogP3 = N3.frac (19765240979534941627716967679019911126375616156276171710410881483361) (174294306536756985224711068827950618198831523135277862913860930723371008609) := rfl
  have hBridge2 : q11EdgeS004G038082F02LogP2 = N3.frac (731029229993318893502907389107514210144331841) (31202457513501565094951418017063787577044279863361) := rfl
  have hBridge3 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt4 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge8 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge10 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge9.trans hBridge8
  have hInt11 : (31202457513501565094951418017063787577044279863361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174294306536756985224711068827950618198831523135277862913860930723371008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731029229993318893502907389107514210144331841 : Int) * (27037552218966103986721 : Int) * (174294306536756985224711068827950618198831523135277862913860930723371008609 : Int) = (19765240979534941627716967679019911126375616156276171710410881483361 : Int) * 31202457513501565094951418017063787577044279863361 * 5585915995922384536244769 := rfl
  have hBridge15 : (q11EdgeS004G038082F02LogP2 * (q11EdgeS004G038082F02LogY ^ 2)) = N3.frac (19765240979534941627716967679019911126375616156276171710410881483361) (174294306536756985224711068827950618198831523135277862913860930723371008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174294306536756985224711068827950618198831523135277862913860930723371008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174294306536756985224711068827950618198831523135277862913860930723371008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19765240979534941627716967679019911126375616156276171710410881483361 : Int) * 174294306536756985224711068827950618198831523135277862913860930723371008609 = (19765240979534941627716967679019911126375616156276171710410881483361 : Int) * 174294306536756985224711068827950618198831523135277862913860930723371008609 := rfl
  have hBridge19 : (q11EdgeS004G038082F02LogP2 * (q11EdgeS004G038082F02LogY ^ 2)) = q11EdgeS004G038082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 2 q11EdgeS004G038082F02LogP2 q11EdgeS004G038082F02LogP3 q11EdgeS004G038082F02LogP2_exact hBridge19
theorem q11EdgeS004G038082F02LogP4_exact : (q11EdgeS004G038082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F02LogP4 := by
  have hBridge1 : q11EdgeS004G038082F02LogP4 = N3.frac (534403735104624731723809420025178493609218157316372029473269809996705845746752900326449281) (973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321) := rfl
  have hBridge2 : q11EdgeS004G038082F02LogP3 = N3.frac (19765240979534941627716967679019911126375616156276171710410881483361) (174294306536756985224711068827950618198831523135277862913860930723371008609) := rfl
  have hBridge3 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt4 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge8 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge10 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge9.trans hBridge8
  have hInt11 : (174294306536756985224711068827950618198831523135277862913860930723371008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19765240979534941627716967679019911126375616156276171710410881483361 : Int) * (27037552218966103986721 : Int) * (973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321 : Int) = (534403735104624731723809420025178493609218157316372029473269809996705845746752900326449281 : Int) * 174294306536756985224711068827950618198831523135277862913860930723371008609 * 5585915995922384536244769 := rfl
  have hBridge15 : (q11EdgeS004G038082F02LogP3 * (q11EdgeS004G038082F02LogY ^ 2)) = N3.frac (534403735104624731723809420025178493609218157316372029473269809996705845746752900326449281) (973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (534403735104624731723809420025178493609218157316372029473269809996705845746752900326449281 : Int) * 973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321 = (534403735104624731723809420025178493609218157316372029473269809996705845746752900326449281 : Int) * 973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321 := rfl
  have hBridge19 : (q11EdgeS004G038082F02LogP3 * (q11EdgeS004G038082F02LogY ^ 2)) = q11EdgeS004G038082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 3 q11EdgeS004G038082F02LogP3 q11EdgeS004G038082F02LogP4 q11EdgeS004G038082F02LogP3_exact hBridge19
theorem q11EdgeS004G038082F02LogP5_exact : (q11EdgeS004G038082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F02LogP5 := by
  have hBridge1 : q11EdgeS004G038082F02LogP5 = N3.frac (14448968893901820456279909521174045759093354969470642375217335895147012389505192443972385719911907450736303997601) (5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849) := rfl
  have hBridge2 : q11EdgeS004G038082F02LogP4 = N3.frac (534403735104624731723809420025178493609218157316372029473269809996705845746752900326449281) (973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321) := rfl
  have hBridge3 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt4 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge8 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge10 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge9.trans hBridge8
  have hInt11 : (973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (534403735104624731723809420025178493609218157316372029473269809996705845746752900326449281 : Int) * (27037552218966103986721 : Int) * (5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849 : Int) = (14448968893901820456279909521174045759093354969470642375217335895147012389505192443972385719911907450736303997601 : Int) * 973593354881870272299702430497544706738391693795752178295169410034437087089663339238893268830216321 * 5585915995922384536244769 := rfl
  have hBridge15 : (q11EdgeS004G038082F02LogP4 * (q11EdgeS004G038082F02LogY ^ 2)) = N3.frac (14448968893901820456279909521174045759093354969470642375217335895147012389505192443972385719911907450736303997601) (5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14448968893901820456279909521174045759093354969470642375217335895147012389505192443972385719911907450736303997601 : Int) * 5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849 = (14448968893901820456279909521174045759093354969470642375217335895147012389505192443972385719911907450736303997601 : Int) * 5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849 := rfl
  have hBridge19 : (q11EdgeS004G038082F02LogP4 * (q11EdgeS004G038082F02LogY ^ 2)) = q11EdgeS004G038082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 4 q11EdgeS004G038082F02LogP4 q11EdgeS004G038082F02LogP5 q11EdgeS004G038082F02LogP4_exact hBridge19
theorem q11EdgeS004G038082F02LogP6_exact : (q11EdgeS004G038082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F02LogP6 := by
  have hBridge1 : q11EdgeS004G038082F02LogP6 = N3.frac (390664750979087378804334906111030210746911445096245262012367073205549429245073701791935765172807767329306545344535111427988935719856321) (30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881) := rfl
  have hBridge2 : q11EdgeS004G038082F02LogP5 = N3.frac (14448968893901820456279909521174045759093354969470642375217335895147012389505192443972385719911907450736303997601) (5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849) := rfl
  have hBridge3 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hInt4 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge8 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge10 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge9.trans hBridge8
  have hInt11 : (5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14448968893901820456279909521174045759093354969470642375217335895147012389505192443972385719911907450736303997601 : Int) * (27037552218966103986721 : Int) * (30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881 : Int) = (390664750979087378804334906111030210746911445096245262012367073205549429245073701791935765172807767329306545344535111427988935719856321 : Int) * 5438410694558377944687615958065045969570642330623435371986776986992547197840496763740754877386467253589601405543515274674849 * 5585915995922384536244769 := rfl
  have hBridge15 : (q11EdgeS004G038082F02LogP5 * (q11EdgeS004G038082F02LogY ^ 2)) = N3.frac (390664750979087378804334906111030210746911445096245262012367073205549429245073701791935765172807767329306545344535111427988935719856321) (30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (390664750979087378804334906111030210746911445096245262012367073205549429245073701791935765172807767329306545344535111427988935719856321 : Int) * 30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881 = (390664750979087378804334906111030210746911445096245262012367073205549429245073701791935765172807767329306545344535111427988935719856321 : Int) * 30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881 := rfl
  have hBridge19 : (q11EdgeS004G038082F02LogP5 * (q11EdgeS004G038082F02LogY ^ 2)) = q11EdgeS004G038082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02LogY ^ 2) 5 q11EdgeS004G038082F02LogP5 q11EdgeS004G038082F02LogP6 q11EdgeS004G038082F02LogP5_exact hBridge19
def q11EdgeS004G038082F02LogPositive : QI := ⟨((3201732249413 : Rat) / 1099511627776), ((3201732249415 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082F02LogPositive_exact : logPos q11EdgeS004G038082F02LogArgument q11EdgeS004G038082F02LogK = q11EdgeS004G038082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082F02LogArgument q11EdgeS004G038082F02LogK q11EdgeS004G038082F02LogDown q11EdgeS004G038082F02LogUp q11EdgeS004G038082F02LogY q11EdgeS004G038082F02LogH0 q11EdgeS004G038082F02LogP6 q11EdgeS004G038082F02LogPositive
    q11EdgeS004G038082F02LogDown_exact q11EdgeS004G038082F02LogUp_exact q11EdgeS004G038082F02LogY_exact q11EdgeS004G038082F02LogH0_exact q11EdgeS004G038082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F02LogDown = N3.frac (1263942623087) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082F02LogUp = N3.frac (78996413943) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G038082F02LogY = N3.frac (164430995311) (2363454250863) := rfl
  have hBridge7 : q11EdgeS004G038082F02LogH0 = N3.frac (63550792583820582414224769432892216610862258712556623704088050364546781449775791219783928124850150633222966163970504392601356) (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905) := rfl
  have hBridge8 : q11EdgeS004G038082F02LogP6 = N3.frac (390664750979087378804334906111030210746911445096245262012367073205549429245073701791935765172807767329306545344535111427988935719856321) (30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1263942623087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263942623086 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2363454250863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363454250862 rfl
  have hInt15 : (0 : Int) * 2363454250863 ≤ (164430995311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164430995311 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G038082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164430995311 : Int) * (63550792583820582414224769432892216610862258712556623704088050364546781449775791219783928124850150633222966163970504392601356 : Int) * (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 : Int) = (10449720077360535761418682122319956198709088374031267089108893661023923661208224908061606055930396141349129230125345664922138471528241716 : Int) * 2363454250863 * 63448124769847742688022186177425536311657493857273412673179064848246383974805795576975473569508784625212016398007678204539905 := rfl
  have hBridge21 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0) = N3.frac (10449720077360535761418682122319956198709088374031267089108893661023923661208224908061606055930396141349129230125345664922138471528241716) (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10449720077360535761418682122319956198709088374031267089108893661023923661208224908061606055930396141349129230125345664922138471528241716 : Int) * (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 : Int) = (20899440154721071522837364244639912397418176748062534178217787322047847322416449816123212111860792282698258460250691329844276943056483432 : Int) * 1 * 149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) = N3.frac (20899440154721071522837364244639912397418176748062534178217787322047847322416449816123212111860792282698258460250691329844276943056483432) (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71798207465182993092106461545260505388268735144351050267220588172436894161636684963013170986675390826645413139206486614142474341948833795151389659681672369392303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164430995311 : Int) * (390664750979087378804334906111030210746911445096245262012367073205549429245073701791935765172807767329306545344535111427988935719856321 : Int) * (71798207465182993092106461545260505388268735144351050267220588172436894161636684963013170986675390826645413139206486614142474341948833795151389659681672369392303 : Int) = (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831 : Int) * 2363454250863 * 30378505291129008748894600771292469453404200231954236248509605079079954680058090430192604297468069592601789977864450671404133764183108836001952114881 := rfl
  have hBridge31 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) = N3.frac (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831) (71798207465182993092106461545260505388268735144351050267220588172436894161636684963013170986675390826645413139206486614142474341948833795151389659681672369392303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2363454250863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (164430995311 : Int) * (164430995311 : Int) * (5585915995922384536244769 : Int) = (27037552218966103986721 : Int) * 2363454250863 * 2363454250863 := rfl
  have hBridge36 : (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) = N3.frac (27037552218966103986721) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G038082F02LogY ^ 2) = (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogY) := pow_two q11EdgeS004G038082F02LogY
  have hBridge38 : (q11EdgeS004G038082F02LogY ^ 2) = N3.frac (27037552218966103986721) (5585915995922384536244769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5585915995922384536244769 - (27037552218966103986721 : Int) * 1) * (5585915995922384536244769 : Int) = (5558878443703418432258048 : Int) * 1 * 5585915995922384536244769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2)) = N3.frac (5558878443703418432258048) (5585915995922384536244769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71798207465182993092106461545260505388268735144351050267220588172436894161636684963013170986675390826645413139206486614142474341948833795151389659681672369392303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5585915995922384536244769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71450682048584332793617266119267661427878243566152819837179705616131262068978769531814518536108071199063154864546461897477453775680783912925749033797074840190976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5558878443703418432258048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831 : Int) * 5585915995922384536244769 * (71450682048584332793617266119267661427878243566152819837179705616131262068978769531814518536108071199063154864546461897477453775680783912925749033797074840190976 : Int) = (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831 : Int) * 71798207465182993092106461545260505388268735144351050267220588172436894161636684963013170986675390826645413139206486614142474341948833795151389659681672369392303 * (5558878443703418432258048 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))) = N3.frac (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831) (71450682048584332793617266119267661427878243566152819837179705616131262068978769531814518536108071199063154864546461897477453775680783912925749033797074840190976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71450682048584332793617266119267661427878243566152819837179705616131262068978769531814518536108071199063154864546461897477453775680783912925749033797074840190976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831 : Int) * (35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488 : Int) = (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831 : Int) * 1 * 71450682048584332793617266119267661427878243566152819837179705616131262068978769531814518536108071199063154864546461897477453775680783912925749033797074840190976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2)))) = N3.frac (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831) (35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G038082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G038082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G038082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G038082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((78996413943 : Int) * 1099511627776 - (1263942623087 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G038082F02LogUp - q11EdgeS004G038082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1263942623087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1263942623087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1263942623087 : Int) = (1 : Int) * 1099511627776 * (1263942623087 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G038082F02LogUp - q11EdgeS004G038082F02LogDown) / q11EdgeS004G038082F02LogDown) = N3.frac (1) (1263942623087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20899440154721071522837364244639912397418176748062534178217787322047847322416449816123212111860792282698258460250691329844276943056483432 : Int) * 35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488 - (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831 : Int) * 149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015) * (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) = (174266171042320652583515623297720528782997776424284132499176053557292565488629449853024149050183169620733874855428750711862259190314141986018362918530409026112019 : Int) * 149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 * 35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) = N3.frac (174266171042320652583515623297720528782997776424284132499176053557292565488629449853024149050183169620733874855428750711862259190314141986018362918530409026112019) (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G038082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((174266171042320652583515623297720528782997776424284132499176053557292565488629449853024149050183169620733874855428750711862259190314141986018362918530409026112019 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080) * (119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 : Int) = (347239960462247236260551990479960590099896005198268090008168527171465497009793555461063118427673598003616055718385601550819826717639089916298881476032717157396721518893674074019 : Int) * 1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) + ((q11EdgeS004G038082F02LogK : Rat) * L2.lo)) = N3.frac (347239960462247236260551990479960590099896005198268090008168527171465497009793555461063118427673598003616055718385601550819826717639089916298881476032717157396721518893674074019) (119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20899440154721071522837364244639912397418176748062534178217787322047847322416449816123212111860792282698258460250691329844276943056483432 : Int) * 35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488 + (64237393836415299443234873733216433828704737636352938621661496638272491939375440129199202100743151094429583550428861786690511203511575127944710831 : Int) * 149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015) * (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) = (174266171042325149201084172368681555224159101574652141830810598262996081793394128927459905330992213564880926876005360782710789210639210321802608728789365155870189 : Int) * 149956740196582650985291061955090784525434466238282157793255876963567054216423279851291286736548041125278078438498908736632834057364188015 * 35725341024292166396808633059633830713939121783076409918589852808065631034489384765907259268054035599531577432273230948738726887840391956462874516898537420095488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) = N3.frac (174266171042325149201084172368681555224159101574652141830810598262996081793394128927459905330992213564880926876005360782710789210639210321802608728789365155870189) (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1263942623087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((174266171042325149201084172368681555224159101574652141830810598262996081793394128927459905330992213564880926876005360782710789210639210321802608728789365155870189 : Int) * 1263942623087 + (1 : Int) * 1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080) * (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) = (174266171043314424278141336293585707218739414775672645760694202247803524513524668879632854158723697960252291849418632927298169271345299332136572262335892117698029 : Int) * 1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 * 1263942623087 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) + ((q11EdgeS004G038082F02LogUp - q11EdgeS004G038082F02LogDown) / q11EdgeS004G038082F02LogDown)) = N3.frac (174266171043314424278141336293585707218739414775672645760694202247803524513524668879632854158723697960252291849418632927298169271345299332136572262335892117698029) (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G038082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((174266171043314424278141336293585707218739414775672645760694202247803524513524668879632854158723697960252291849418632927298169271345299332136572262335892117698029 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080) * (119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 : Int) = (347239960462342009715182580989305271051137960667374501900245937463150759347811762860406408132317709847368481226075787784280284607343737903563670209334179136832719713813812932701 : Int) * 1250386935850225823888302157087184074987869262407674347150644848282297086207128466806754074381891245983605210129563083205855441074413718476200608091448809703342080 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) + ((q11EdgeS004G038082F02LogUp - q11EdgeS004G038082F02LogDown) / q11EdgeS004G038082F02LogDown)) + ((q11EdgeS004G038082F02LogK : Rat) * L2.hi)) = N3.frac (347239960462342009715182580989305271051137960667374501900245937463150759347811762860406408132317709847368481226075787784280284607343737903563670209334179136832719713813812932701) (119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3201732249413 : Int) * 119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 ≤ (347239960462247236260551990479960590099896005198268090008168527171465497009793555461063118427673598003616055718385601550819826717639089916298881476032717157396721518893674074019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113423275033711124998449397806408726146753714383376850421749881885393899861433675016843161355835863280977547940268027274107172236136393467106746733686332740550719793840200351744 rfl
  have hInt114 : (347239960462247236260551990479960590099896005198268090008168527171465497009793555461063118427673598003616055718385601550819826717639089916298881476032717157396721518893674074019 : Int) * 1099511627776 < ((3201732249413 : Int)+1) * 119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5822915595315843374687328295198031492928031375411672980525665932055391959772271600927422214824846670767028526250668862925855515253464633422028299448967867449280206159799648255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) + ((q11EdgeS004G038082F02LogK : Rat) * L2.lo))) = N3.frac (3201732249413) 1099511627776 := root129_rdn_cert (3201732249413 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3201732249415 : Int)-1) * 119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 < (347239960462342009715182580989305271051137960667374501900245937463150759347811762860406408132317709847368481226075787784280284607343737903563670209334179136832719713813812932701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98381599775519612318979763452224515169568588241345755028952085611931355617735864975062257883205099237852842926443742776533524835336513447613571230800445840590330627236850302975 rfl
  have hInt118 : (347239960462342009715182580989305271051137960667374501900245937463150759347811762860406408132317709847368481226075787784280284607343737903563670209334179136832719713813812932701 : Int) * 1099511627776 ≤ (3201732249415 : Int) * 119246190629026968373136726101606757639681745758788523402275547817449291821205946617770583570660709951744576466518696137033027751389858100528775033135300608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20864590853507356054156962649382242470113157517442768373323462205517936203470081642708325687455610713891733540074953360499502916053344652915203802334854767409669372763149697024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) + ((q11EdgeS004G038082F02LogUp - q11EdgeS004G038082F02LogDown) / q11EdgeS004G038082F02LogDown)) + ((q11EdgeS004G038082F02LogK : Rat) * L2.hi))) = N3.frac (3201732249415) 1099511627776 := root129_rup_cert (3201732249415 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G038082F02LogPositive.lo = N3.frac (3201732249413) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G038082F02LogPositive.hi = N3.frac (3201732249415) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3201732249413 : Int) * 1099511627776 = (3201732249413 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) + ((q11EdgeS004G038082F02LogK : Rat) * L2.lo))) = q11EdgeS004G038082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3201732249415 : Int) * 1099511627776 = (3201732249415 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F02LogY * q11EdgeS004G038082F02LogP6) / ((1 : Rat) - (q11EdgeS004G038082F02LogY ^ 2))))) + ((q11EdgeS004G038082F02LogUp - q11EdgeS004G038082F02LogDown) / q11EdgeS004G038082F02LogDown)) + ((q11EdgeS004G038082F02LogK : Rat) * L2.hi))) = q11EdgeS004G038082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G038082F02LogValue : QI := ⟨((3201732249413 : Rat) / 1099511627776), ((3201732249415 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082F02LogValue_exact : logI q11EdgeS004G038082F02LogArgument = q11EdgeS004G038082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082F02LogArgument q11EdgeS004G038082F02LogK q11EdgeS004G038082F02LogPositive q11EdgeS004G038082F02LogValue q11EdgeS004G038082F02LogK_exact q11EdgeS004G038082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F02LogArgument = N3.frac (1466822404876703579285116552207380239332361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (1466822404876703579285116552207380239332361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1466822404876703579285116552207380239332360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F02LogPositive.lo = N3.frac (3201732249413) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G038082F02LogPositive.hi = N3.frac (3201732249415) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G038082F02LogValue.lo = N3.frac (3201732249413) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G038082F02LogValue.hi = N3.frac (3201732249415) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3201732249413 : Int) * 1099511627776 = (3201732249413 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G038082F02LogPositive.lo = q11EdgeS004G038082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3201732249415 : Int) * 1099511627776 = (3201732249415 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G038082F02LogPositive.hi = q11EdgeS004G038082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082F02AtanMagnitude : Rat := ((1174904004797809385981 : Rat) / 293977863770000000000)
def q11EdgeS004G038082F02AtanReduced : Rat := ((293977863770000000000 : Rat) / 1174904004797809385981)
def q11EdgeS004G038082F02AtanRatio : Rat := ((1007450282190614019 : Rat) / 4993593882961237543924)
def q11EdgeS004G038082F02AtanDown : Rat := ((221824867 : Rat) / 1099511627776)
def q11EdgeS004G038082F02AtanUp : Rat := ((55456217 : Rat) / 274877906944)
def q11EdgeS004G038082F02AtanIndex : Nat := 1
theorem q11EdgeS004G038082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082F02AtanArgument = q11EdgeS004G038082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082F02AtanArgument = N3.frac (1174904004797809385981) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (1174904004797809385981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174904004797809385981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082F02AtanMagnitude = N3.frac (1174904004797809385981) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1174904004797809385981 : Int) * 293977863770000000000 = (1174904004797809385981 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082F02AtanArgument = q11EdgeS004G038082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082F02AtanMagnitude = q11EdgeS004G038082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G038082F02AtanMagnitude = N3.frac (1174904004797809385981) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (1 : Int) * 293977863770000000000 < (1174904004797809385981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880926141027809385980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293977863770000000000 * (1174904004797809385981 : Int) = (293977863770000000000 : Int) * 1 * (1174904004797809385981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082F02AtanMagnitude) = N3.frac (293977863770000000000) (1174904004797809385981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082F02AtanReduced = N3.frac (293977863770000000000) (1174904004797809385981) := rfl
  have hInt14 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293977863770000000000 : Int) * 1174904004797809385981 = (293977863770000000000 : Int) * 1174904004797809385981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082F02AtanMagnitude) = q11EdgeS004G038082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082F02AtanIndex_exact : atIdx q11EdgeS004G038082F02AtanReduced = q11EdgeS004G038082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G038082F02AtanReduced = N3.frac (293977863770000000000) (1174904004797809385981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1174904004797809385981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1174904004797809385980 rfl
  have hInt12 : (1 : Int) * 1174904004797809385981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176918905362190614019 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1174904004797809385981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1174904004797809385980 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (293977863770000000000 : Int) * 8 < (3 : Int) * 1174904004797809385981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1172889104233428157942 rfl
  have hBridge25 : q11EdgeS004G038082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G038082F02AtanIndex]
theorem q11EdgeS004G038082F02AtanRatio_exact : (q11EdgeS004G038082F02AtanReduced - (q11EdgeS004G038082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082F02AtanReduced * ((q11EdgeS004G038082F02AtanIndex : Rat) / 4)) = q11EdgeS004G038082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G038082F02AtanReduced = N3.frac (293977863770000000000) (1174904004797809385981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G038082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G038082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4699616019191237543924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293977863770000000000 : Int) * 4 - (1 : Int) * 1174904004797809385981) * (4699616019191237543924 : Int) = (1007450282190614019 : Int) * 1174904004797809385981 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082F02AtanReduced - ((q11EdgeS004G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1007450282190614019) (4699616019191237543924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293977863770000000000 : Int) * (1 : Int) * (1174904004797809385981 : Int) = (73494465942500000000 : Int) * 1174904004797809385981 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082F02AtanReduced * ((q11EdgeS004G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (73494465942500000000) (1174904004797809385981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1174904004797809385981 + (73494465942500000000 : Int) * 1) * (1174904004797809385981 : Int) = (1248398470740309385981 : Int) * 1 * 1174904004797809385981 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082F02AtanReduced * ((q11EdgeS004G038082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1248398470740309385981) (1174904004797809385981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4699616019191237543924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1174904004797809385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4993593882961237543924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1248398470740309385981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1007450282190614019 : Int) * 1174904004797809385981 * (4993593882961237543924 : Int) = (1007450282190614019 : Int) * 4699616019191237543924 * (1248398470740309385981 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082F02AtanReduced - ((q11EdgeS004G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F02AtanReduced * ((q11EdgeS004G038082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1007450282190614019) (4993593882961237543924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082F02AtanRatio = N3.frac (1007450282190614019) (4993593882961237543924) := rfl
  have hInt35 : (4993593882961237543924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4993593882961237543924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1007450282190614019 : Int) * 4993593882961237543924 = (1007450282190614019 : Int) * 4993593882961237543924 := rfl
  have hBridge38 : ((q11EdgeS004G038082F02AtanReduced - ((q11EdgeS004G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F02AtanReduced * ((q11EdgeS004G038082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082F02AtanDown_exact : rdn q11EdgeS004G038082F02AtanRatio = q11EdgeS004G038082F02AtanDown := by
  have hBridge1 : q11EdgeS004G038082F02AtanRatio = N3.frac (1007450282190614019) (4993593882961237543924) := rfl
  have hInt2 : 0 < (4993593882961237543924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (221824867 : Int) * 4993593882961237543924 ≤ (1007450282190614019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734902478803267433636 rfl
  have hInt4 : (1007450282190614019 : Int) * 1099511627776 < ((221824867 : Int)+1) * 4993593882961237543924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4258691404157970110287 rfl
  have hBridge5 : (rdn q11EdgeS004G038082F02AtanRatio) = N3.frac (221824867) 1099511627776 := root129_rdn_cert (221824867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221824867 : Int) * 1099511627776 = (221824867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082F02AtanRatio) = q11EdgeS004G038082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082F02AtanUp_exact : rup q11EdgeS004G038082F02AtanRatio = q11EdgeS004G038082F02AtanUp := by
  have hBridge1 : q11EdgeS004G038082F02AtanRatio = N3.frac (1007450282190614019) (4993593882961237543924) := rfl
  have hInt2 : 0 < (4993593882961237543924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((221824868 : Int)-1) * 4993593882961237543924 < (1007450282190614019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734902478803267433635 rfl
  have hInt4 : (1007450282190614019 : Int) * 1099511627776 ≤ (221824868 : Int) * 4993593882961237543924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4258691404157970110288 rfl
  have hBridge5 : (rup q11EdgeS004G038082F02AtanRatio) = N3.frac (221824868) 1099511627776 := root129_rup_cert (221824868 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F02AtanUp = N3.frac (55456217) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221824868 : Int) * 274877906944 = (55456217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082F02AtanRatio) = q11EdgeS004G038082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082F02AtanH0 : Rat := ((813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G038082F02AtanH1 : Rat := ((224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G038082F02AtanH2 : Rat := ((111311361844861220960325705956262070175099559879010663723684431319243632983 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G038082F02AtanH3 : Rat := ((13153514319571014395971755278233846619182630496429 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G038082F02AtanH4 : Rat := ((1208925779354952395059885 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G038082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F02AtanP1 : Rat := ((49206271619567689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G038082F02AtanP2 : Rat := ((2421257166698672599419559252800721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G038082F02AtanP3 : Rat := ((119141037805399766513497617083868854177700487503769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G038082F02AtanP4 : Rat := ((5862486267289683632553053963990386490786957506898457312282538119841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G038082F02AtanP5 : Rat := ((288471091634241676746575576991756013422215010663624913880384953928770180875293417449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G038082F02AtanP6 : Rat := ((14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G038082F02AtanH6_exact : hsum (-q11EdgeS004G038082F02AtanDown ^ 2) 6 0 = q11EdgeS004G038082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge8 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (-49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082F02AtanH5_exact : hsum (-q11EdgeS004G038082F02AtanDown ^ 2) 5 1 = q11EdgeS004G038082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge8 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (-49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-49206271619567689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH6)) = q11EdgeS004G038082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F02AtanDown ^ 2) 5 0 q11EdgeS004G038082F02AtanH6 q11EdgeS004G038082F02AtanH5 q11EdgeS004G038082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_47570a68fb4fe680 : q11EdgeS004G038082F02AtanH4 = N3.frac (1208925779354952395059885) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanH4_exact : hsum (-q11EdgeS004G038082F02AtanDown ^ 2) 4 2 = q11EdgeS004G038082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge8 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (-49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F02AtanH4 = N3.frac (1208925779354952395059885) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47570a68fb4fe680
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-49206271619567689 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-4473297419960699 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH5) = N3.frac (-4473297419960699) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-4473297419960699 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208925779354952395059885 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH5)) = N3.frac (1208925779354952395059885) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208925779354952395059885 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208925779354952395059885 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH5)) = q11EdgeS004G038082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F02AtanDown ^ 2) 4 1 q11EdgeS004G038082F02AtanH5 q11EdgeS004G038082F02AtanH4 q11EdgeS004G038082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b5ed6201d1b46143 : q11EdgeS004G038082F02AtanH3 = N3.frac (13153514319571014395971755278233846619182630496429) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanH3_exact : hsum (-q11EdgeS004G038082F02AtanDown ^ 2) 3 3 = q11EdgeS004G038082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge8 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (-49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F02AtanH3 = N3.frac (13153514319571014395971755278233846619182630496429) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5ed6201d1b46143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F02AtanH4 = N3.frac (1208925779354952395059885) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47570a68fb4fe680
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-49206271619567689 : Int) * (1208925779354952395059885 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-59486730266837344030887528651102966055765 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH4) = N3.frac (-59486730266837344030887528651102966055765) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-59486730266837344030887528651102966055765 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13153514319571014395971755278233846619182630496429 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH4)) = N3.frac (13153514319571014395971755278233846619182630496429) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13153514319571014395971755278233846619182630496429 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13153514319571014395971755278233846619182630496429 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH4)) = q11EdgeS004G038082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F02AtanDown ^ 2) 3 2 q11EdgeS004G038082F02AtanH4 q11EdgeS004G038082F02AtanH3 q11EdgeS004G038082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_043d245bde4920be : q11EdgeS004G038082F02AtanH2 = N3.frac (111311361844861220960325705956262070175099559879010663723684431319243632983) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanH2_exact : hsum (-q11EdgeS004G038082F02AtanDown ^ 2) 2 4 = q11EdgeS004G038082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge8 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (-49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F02AtanH2 = N3.frac (111311361844861220960325705956262070175099559879010663723684431319243632983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_043d245bde4920be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F02AtanH3 = N3.frac (13153514319571014395971755278233846619182630496429) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5ed6201d1b46143
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-49206271619567689 : Int) * (13153514319571014395971755278233846619182630496429 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-647235398360684407318108359264406385124830666127595351872438282581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH3) = N3.frac (-647235398360684407318108359264406385124830666127595351872438282581) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-647235398360684407318108359264406385124830666127595351872438282581 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111311361844861220960325705956262070175099559879010663723684431319243632983 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH3)) = N3.frac (111311361844861220960325705956262070175099559879010663723684431319243632983) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111311361844861220960325705956262070175099559879010663723684431319243632983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111311361844861220960325705956262070175099559879010663723684431319243632983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH3)) = q11EdgeS004G038082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F02AtanDown ^ 2) 2 3 q11EdgeS004G038082F02AtanH3 q11EdgeS004G038082F02AtanH2 q11EdgeS004G038082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cbb8ab9cc80aa2f3 : q11EdgeS004G038082F02AtanH1 = N3.frac (224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanH1_exact : hsum (-q11EdgeS004G038082F02AtanDown ^ 2) 1 5 = q11EdgeS004G038082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge8 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (-49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F02AtanH1 = N3.frac (224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cbb8ab9cc80aa2f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F02AtanH2 = N3.frac (111311361844861220960325705956262070175099559879010663723684431319243632983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_043d245bde4920be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-49206271619567689 : Int) * (111311361844861220960325705956262070175099559879010663723684431319243632983 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-5477217105282224413628110131657503898671792292129585590233241775614887397329035308241486287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH2) = N3.frac (-5477217105282224413628110131657503898671792292129585590233241775614887397329035308241486287) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-5477217105282224413628110131657503898671792292129585590233241775614887397329035308241486287 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH2)) = N3.frac (224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH2)) = q11EdgeS004G038082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F02AtanDown ^ 2) 1 4 q11EdgeS004G038082F02AtanH2 q11EdgeS004G038082F02AtanH1 q11EdgeS004G038082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_422a8a8de4c6f784 : q11EdgeS004G038082F02AtanH0 = N3.frac (813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanH0_exact : hsum (-q11EdgeS004G038082F02AtanDown ^ 2) 0 6 = q11EdgeS004G038082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge8 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (-49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F02AtanH0 = N3.frac (813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_422a8a8de4c6f784
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F02AtanH1 = N3.frac (224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cbb8ab9cc80aa2f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-49206271619567689 : Int) * (224278633294478453369252865519692840375780076175656248714853778588091295592079860423375710886854193 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-11035915348353524102486791382570823286954253366167938345501796829250793236386393996635605790669648531144695836969977 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH1) = N3.frac (-11035915348353524102486791382570823286954253366167938345501796829250793236386393996635605790669648531144695836969977) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-11035915348353524102486791382570823286954253366167938345501796829250793236386393996635605790669648531144695836969977 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH1)) = N3.frac (813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F02AtanDown ^ 2)) * q11EdgeS004G038082F02AtanH1)) = q11EdgeS004G038082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F02AtanDown ^ 2) 0 5 q11EdgeS004G038082F02AtanH1 q11EdgeS004G038082F02AtanH0 q11EdgeS004G038082F02AtanH1_exact hBridge33
theorem q11EdgeS004G038082F02AtanP0_exact : (q11EdgeS004G038082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c2942ba4344efdbf : q11EdgeS004G038082F02AtanP1 = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanP1_exact : (q11EdgeS004G038082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G038082F02AtanP1 = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2942ba4344efdbf
  have hBridge2 : q11EdgeS004G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge10 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (49206271619567689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F02AtanP0 * (q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49206271619567689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (49206271619567689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F02AtanP0 * (q11EdgeS004G038082F02AtanDown ^ 2)) = q11EdgeS004G038082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02AtanDown ^ 2) 0 q11EdgeS004G038082F02AtanP0 q11EdgeS004G038082F02AtanP1 q11EdgeS004G038082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5080799205ec6b02 : q11EdgeS004G038082F02AtanP2 = N3.frac (2421257166698672599419559252800721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanP2_exact : (q11EdgeS004G038082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G038082F02AtanP2 = N3.frac (2421257166698672599419559252800721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5080799205ec6b02
  have hBridge2 : q11EdgeS004G038082F02AtanP1 = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2942ba4344efdbf
  have hBridge3 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge10 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49206271619567689 : Int) * (49206271619567689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2421257166698672599419559252800721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F02AtanP1 * (q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (2421257166698672599419559252800721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2421257166698672599419559252800721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2421257166698672599419559252800721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F02AtanP1 * (q11EdgeS004G038082F02AtanDown ^ 2)) = q11EdgeS004G038082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02AtanDown ^ 2) 1 q11EdgeS004G038082F02AtanP1 q11EdgeS004G038082F02AtanP2 q11EdgeS004G038082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1f5cedc8f5ee2e45 : q11EdgeS004G038082F02AtanP3 = N3.frac (119141037805399766513497617083868854177700487503769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanP3_exact : (q11EdgeS004G038082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G038082F02AtanP3 = N3.frac (119141037805399766513497617083868854177700487503769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f5cedc8f5ee2e45
  have hBridge2 : q11EdgeS004G038082F02AtanP2 = N3.frac (2421257166698672599419559252800721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5080799205ec6b02
  have hBridge3 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge10 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2421257166698672599419559252800721 : Int) * (49206271619567689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (119141037805399766513497617083868854177700487503769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F02AtanP2 * (q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (119141037805399766513497617083868854177700487503769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119141037805399766513497617083868854177700487503769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (119141037805399766513497617083868854177700487503769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F02AtanP2 * (q11EdgeS004G038082F02AtanDown ^ 2)) = q11EdgeS004G038082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02AtanDown ^ 2) 2 q11EdgeS004G038082F02AtanP2 q11EdgeS004G038082F02AtanP3 q11EdgeS004G038082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ec335f735793076 : q11EdgeS004G038082F02AtanP4 = N3.frac (5862486267289683632553053963990386490786957506898457312282538119841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanP4_exact : (q11EdgeS004G038082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G038082F02AtanP4 = N3.frac (5862486267289683632553053963990386490786957506898457312282538119841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ec335f735793076
  have hBridge2 : q11EdgeS004G038082F02AtanP3 = N3.frac (119141037805399766513497617083868854177700487503769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f5cedc8f5ee2e45
  have hBridge3 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge10 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119141037805399766513497617083868854177700487503769 : Int) * (49206271619567689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5862486267289683632553053963990386490786957506898457312282538119841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F02AtanP3 * (q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (5862486267289683632553053963990386490786957506898457312282538119841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5862486267289683632553053963990386490786957506898457312282538119841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5862486267289683632553053963990386490786957506898457312282538119841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F02AtanP3 * (q11EdgeS004G038082F02AtanDown ^ 2)) = q11EdgeS004G038082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02AtanDown ^ 2) 3 q11EdgeS004G038082F02AtanP3 q11EdgeS004G038082F02AtanP4 q11EdgeS004G038082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bdb816c57b20930d : q11EdgeS004G038082F02AtanP5 = N3.frac (288471091634241676746575576991756013422215010663624913880384953928770180875293417449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanP5_exact : (q11EdgeS004G038082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G038082F02AtanP5 = N3.frac (288471091634241676746575576991756013422215010663624913880384953928770180875293417449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bdb816c57b20930d
  have hBridge2 : q11EdgeS004G038082F02AtanP4 = N3.frac (5862486267289683632553053963990386490786957506898457312282538119841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ec335f735793076
  have hBridge3 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge10 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5862486267289683632553053963990386490786957506898457312282538119841 : Int) * (49206271619567689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (288471091634241676746575576991756013422215010663624913880384953928770180875293417449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F02AtanP4 * (q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (288471091634241676746575576991756013422215010663624913880384953928770180875293417449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288471091634241676746575576991756013422215010663624913880384953928770180875293417449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (288471091634241676746575576991756013422215010663624913880384953928770180875293417449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F02AtanP4 * (q11EdgeS004G038082F02AtanDown ^ 2)) = q11EdgeS004G038082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02AtanDown ^ 2) 4 q11EdgeS004G038082F02AtanP4 q11EdgeS004G038082F02AtanP5 q11EdgeS004G038082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad184b67e3cd0e0b : q11EdgeS004G038082F02AtanP6 = N3.frac (14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanP6_exact : (q11EdgeS004G038082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G038082F02AtanP6 = N3.frac (14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad184b67e3cd0e0b
  have hBridge2 : q11EdgeS004G038082F02AtanP5 = N3.frac (288471091634241676746575576991756013422215010663624913880384953928770180875293417449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bdb816c57b20930d
  have hBridge3 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (221824867 : Int) * (221824867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49206271619567689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F02AtanDown ^ 2) = (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanDown) := pow_two q11EdgeS004G038082F02AtanDown
  have hBridge10 : (q11EdgeS004G038082F02AtanDown ^ 2) = N3.frac (49206271619567689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288471091634241676746575576991756013422215010663624913880384953928770180875293417449 : Int) * (49206271619567689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F02AtanP5 * (q11EdgeS004G038082F02AtanDown ^ 2)) = N3.frac (14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F02AtanP5 * (q11EdgeS004G038082F02AtanDown ^ 2)) = q11EdgeS004G038082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F02AtanDown ^ 2) 5 q11EdgeS004G038082F02AtanP5 q11EdgeS004G038082F02AtanP6 q11EdgeS004G038082F02AtanP5_exact hBridge19
def q11EdgeS004G038082F02AtanSeries : QI := ⟨((2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343 : Rat) / (4095 * 2 ^ 520)), ((2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G038082F02AtanShifted : QI := ⟨((328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559 : Rat) / (390529632568359375 * 2 ^ 520)), ((328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G038082F02AtanPositive : QI := ⟨((1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807 : Rat) / (390529632568359375 * 2 ^ 520)), ((1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G038082F02AtanValue : QI := ⟨((182191264081 : Rat) / 137438953472), ((728765056325 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d14c2e4b72e8c04a : q11EdgeS004G038082F02AtanSeries.lo = N3.frac (2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2ad12ff22ac7b30 : q11EdgeS004G038082F02AtanSeries.hi = N3.frac (2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanSeries_exact : atser q11EdgeS004G038082F02AtanRatio = q11EdgeS004G038082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082F02AtanRatio q11EdgeS004G038082F02AtanDown q11EdgeS004G038082F02AtanUp q11EdgeS004G038082F02AtanH0 q11EdgeS004G038082F02AtanP6 q11EdgeS004G038082F02AtanSeries
    q11EdgeS004G038082F02AtanDown_exact q11EdgeS004G038082F02AtanUp_exact q11EdgeS004G038082F02AtanH0_exact q11EdgeS004G038082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F02AtanDown = N3.frac (221824867) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082F02AtanUp = N3.frac (55456217) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G038082F02AtanH0 = N3.frac (813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_422a8a8de4c6f784
  have hBridge7 : q11EdgeS004G038082F02AtanP6 = N3.frac (14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad184b67e3cd0e0b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (221824867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221824867 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (221824867 : Int) * (813408700561460857388090436694157357843034037786952040373719351808507171684511739921944289647637626232660968026719623443463 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (180434276818688880015819128503653375580602432308563610691278925510248312827462982668123882432496693303255730288618332916636261994421 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanH0) = N3.frac (180434276818688880015819128503653375580602432308563610691278925510248312827462982668123882432496693303255730288618332916636261994421) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (221824867 : Int) * (14194586889347696412620745092798580062956994522836952772722327883035708552888316680529162524789205361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3148712348849496473485973901650947680254286936748035511494411610584787605995213313512262966682749682239511987 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanP6) = N3.frac (3148712348849496473485973901650947680254286936748035511494411610584787605995213313512262966682749682239511987) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3148712348849496473485973901650947680254286936748035511494411610584787605995213313512262966682749682239511987 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3148712348849496473485973901650947680254286936748035511494411610584787605995213313512262966682749682239511987 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanP6) / (13 : Rat)) = N3.frac (3148712348849496473485973901650947680254286936748035511494411610584787605995213313512262966682749682239511987) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((180434276818688880015819128503653375580602432308563610691278925510248312827462982668123882432496693303255730288618332916636261994421 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3148712348849496473485973901650947680254286936748035511494411610584787605995213313512262966682749682239511987 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanH0) - ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanP6) / (13 : Rat))) = N3.frac (2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((180434276818688880015819128503653375580602432308563610691278925510248312827462982668123882432496693303255730288618332916636261994421 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3148712348849496473485973901650947680254286936748035511494411610584787605995213313512262966682749682239511987 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (2835711527864882412578213196867582153812095597261108402979502583733419094573512577604388263454499653375779749830859831190403586596873039270075460154987449153 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanH0) + ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanP6) / (13 : Rat))) = N3.frac (2835711527864882412578213196867582153812095597261108402979502583733419094573512577604388263454499653375779749830859831190403586596873039270075460154987449153) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55456217 : Int) * 1099511627776 - (221824867 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G038082F02AtanUp - q11EdgeS004G038082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((2835711527864882412578213196867582153812095597261108402979502583733419094573512577604388263454499653375779749830859831190403586596873039270075460154987449153 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanH0) + ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F02AtanUp - q11EdgeS004G038082F02AtanDown)) = N3.frac (2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082F02AtanSeries.lo = N3.frac (2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d14c2e4b72e8c04a
  have hBridge52 : q11EdgeS004G038082F02AtanSeries.hi = N3.frac (2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2ad12ff22ac7b30
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanH0) - ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanP6) / (13 : Rat))) = q11EdgeS004G038082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanH0) + ((q11EdgeS004G038082F02AtanDown * q11EdgeS004G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F02AtanUp - q11EdgeS004G038082F02AtanDown)) = q11EdgeS004G038082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2bbd6ec3ab0ceae9 : q11EdgeS004G038082F02AtanShifted.lo = N3.frac (328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a15ab8561752f913 : q11EdgeS004G038082F02AtanShifted.hi = N3.frac (328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanShifted_exact : atanS q11EdgeS004G038082F02AtanReduced = q11EdgeS004G038082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082F02AtanReduced q11EdgeS004G038082F02AtanRatio q11EdgeS004G038082F02AtanIndex q11EdgeS004G038082F02AtanSeries q11EdgeS004G038082F02AtanShifted
    q11EdgeS004G038082F02AtanIndex_exact q11EdgeS004G038082F02AtanRatio_exact q11EdgeS004G038082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082F02AtanSeries.lo = N3.frac (2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d14c2e4b72e8c04a
  have hBridge9 : q11EdgeS004G038082F02AtanSeries.hi = N3.frac (2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2ad12ff22ac7b30
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (2835711527864882412578213196867582153812095595277419623204319805437255536533415539044187493303237281134300435162443639413419199084147370259943160344094897343 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G038082F02AtanSeries.lo) = N3.frac (328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (2835711540648442726122201384375222809815111619301617797192559446501666844239409848071328477847153145420779371730351114132563707353732499676760988484245719873 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G038082F02AtanSeries.hi) = N3.frac (328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082F02AtanShifted.lo = N3.frac (328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bbd6ec3ab0ceae9
  have hBridge21 : q11EdgeS004G038082F02AtanShifted.hi = N3.frac (328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a15ab8561752f913
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G038082F02AtanSeries.lo) = q11EdgeS004G038082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G038082F02AtanSeries.hi) = q11EdgeS004G038082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_168ae9a5da761dcf : q11EdgeS004G038082F02AtanPositive.lo = N3.frac (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1119790faabb1de8 : q11EdgeS004G038082F02AtanPositive.hi = N3.frac (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F02AtanPositive_exact : atanP q11EdgeS004G038082F02AtanMagnitude = q11EdgeS004G038082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082F02AtanMagnitude q11EdgeS004G038082F02AtanReduced q11EdgeS004G038082F02AtanShifted q11EdgeS004G038082F02AtanPositive
    q11EdgeS004G038082F02AtanReduced_exact q11EdgeS004G038082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F02AtanMagnitude = N3.frac (1174904004797809385981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (1 : Int) * 293977863770000000000 < (1174904004797809385981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880926141027809385980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082F02AtanShifted.lo = N3.frac (328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bbd6ec3ab0ceae9
  have hBridge24 : q11EdgeS004G038082F02AtanShifted.hi = N3.frac (328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a15ab8561752f913
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (328652929654914410417870212786624402765771778293543973473499603528673519439043898351548272785120622454081599851702845310069638538447763833885694190964021913344817931509136753 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F02AtanShifted.hi) = N3.frac (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (328652929653695275100863592893956395159374731270127215565755522298972358344456923046525848056673917837751609401313310943714584359883911595890657839855567163384634726300156559 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F02AtanShifted.lo) = N3.frac (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082F02AtanPositive.lo = N3.frac (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_168ae9a5da761dcf
  have hBridge46 : q11EdgeS004G038082F02AtanPositive.hi = N3.frac (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1119790faabb1de8
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F02AtanShifted.hi) = q11EdgeS004G038082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F02AtanShifted.lo) = q11EdgeS004G038082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082F02AtanValue_exact : atanI q11EdgeS004G038082F02AtanArgument = q11EdgeS004G038082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082F02AtanArgument q11EdgeS004G038082F02AtanMagnitude q11EdgeS004G038082F02AtanPositive q11EdgeS004G038082F02AtanValue
    q11EdgeS004G038082F02AtanMagnitude_exact q11EdgeS004G038082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F02AtanArgument = N3.frac (1174904004797809385981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (1174904004797809385981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174904004797809385981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F02AtanPositive.lo = N3.frac (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_168ae9a5da761dcf
  have hBridge10 : q11EdgeS004G038082F02AtanPositive.hi = N3.frac (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1119790faabb1de8
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1457530112648 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1100884165755046664950229503507116199454354935117082439869260272164359880992513304392154760558379774775515035059269659917065866283008498257857961201221745170268836105899999232 rfl
  have hInt13 : (1776926432023312583216036026110230002409631204791176622698116971623382585486838070067415904278505500408343566148101981454496653776073335748578285079819154826971992953231409807 : Int) * 1099511627776 < ((1457530112648 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 239569288178423430820171677343785653378359982737552591424147543071006908635200925832544342249077977577773062090966189161208600272531570197480070846627726829731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS004G038082F02AtanPositive.lo) = N3.frac (1457530112648) 1099511627776 := root129_rdn_cert (1457530112648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1457530112650 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1100884176071955778596687448568243105487853378471226077252683295094557839336509352664223754097552017534732466346342610293910366090346542616968136088728328183028829858494939135 rfl
  have hInt17 : (1776926432024531718539744913272565360494880257718847889870024627442356921737892084448615162955090776175797052112528804582618148440388367231964693763705309919208866318679637361 : Int) * 1099511627776 ≤ (1457530112650 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 239569277861514317173713732282658747344861539383408954040724520140808950291204877560475348709905734818555630803893238784364100465193525838369895959121143816971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS004G038082F02AtanPositive.hi) = N3.frac (1457530112650) 1099511627776 := root129_rup_cert (1457530112650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082F02AtanValue.lo = N3.frac (182191264081) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G038082F02AtanValue.hi = N3.frac (728765056325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1457530112648 : Int) * 137438953472 = (182191264081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082F02AtanPositive.lo) = q11EdgeS004G038082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1457530112650 : Int) * 549755813888 = (728765056325 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082F02AtanPositive.hi) = q11EdgeS004G038082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082F02 : EV := ⟨⟨((1801565601603 : Rat) / 549755813888), ((3603131203213 : Rat) / 1099511627776)⟩, ⟨((3201732249413 : Rat) / 2199023255552), ((3201732249415 : Rat) / 2199023255552)⟩, ⟨((182191264081 : Rat) / 137438953472), ((728765056325 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G038082F02AtU_exact : edge q11EdgeS004G038082F02U q11EdgeS004G038082Y = q11EdgeS004G038082F02 := by
  refine q11Edge082_exact q11EdgeS004G038082F02U q11EdgeS004G038082Y q11EdgeS004G038082F02LogArgument q11EdgeS004G038082F02AtanArgument q11EdgeS004G038082F02LogValue q11EdgeS004G038082F02AtanValue q11EdgeS004G038082F02
    q11EdgeS004G038082F02LogArgument_exact q11EdgeS004G038082F02AtanArgument_exact q11EdgeS004G038082F02LogValue_exact q11EdgeS004G038082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F02U = N3.frac (1174904004797809385981) (282400206314498845000) := rfl
  have hBridge5 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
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
  have hInt17 : 0 < (282400206314498845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282400206314498844999 rfl
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (1174904004797809385981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174904004797809385981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082F02LogValue.lo = N3.frac (3201732249413) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G038082F02LogValue.hi = N3.frac (3201732249415) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3201732249413 : Int) * (2199023255552 : Int) = (3201732249413 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.lo) = N3.frac (3201732249413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3201732249415 : Int) * (2199023255552 : Int) = (3201732249415 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.hi) = N3.frac (3201732249415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082F02AtanValue.lo = N3.frac (182191264081) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G038082F02AtanValue.hi = N3.frac (728765056325) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3201732249413 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1002708993861 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.lo) - (1 : Rat)) = N3.frac (1002708993861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1174904004797809385981 : Int) * (1002708993861 : Int) * (621004621058265717711243837440000 : Int) = (1178086812534070966153870708462641 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.lo) - (1 : Rat))) = N3.frac (1178086812534070966153870708462641) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (60644982525221261495238656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (182191264081 : Int) * (60644982525221261495238656 : Int) = (83687810331387987883390625 : Int) * 56480041262899769 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082F02AtanValue.lo) = N3.frac (83687810331387987883390625) (60644982525221261495238656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (60644982525221261495238656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1178086812534070966153870708462641 : Int) * 60644982525221261495238656 + (83687810331387987883390625 : Int) * 621004621058265717711243837440000) * (621004621058265717711243837440000 : Int) = (2035049990327483962079790708462641 : Int) * 621004621058265717711243837440000 * 60644982525221261495238656 := rfl
  have hBridge57 : ((q11EdgeS004G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F02AtanValue.lo)) = N3.frac (2035049990327483962079790708462641) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3201732249415 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1002708993863 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.hi) - (1 : Rat)) = N3.frac (1002708993863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1174904004797809385981 : Int) * (1002708993863 : Int) * (621004621058265717711243837440000 : Int) = (1178086812536420774163466327234603 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.hi) - (1 : Rat))) = N3.frac (1178086812536420774163466327234603) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (728765056325 : Int) * (242579930100885045980954624 : Int) = (334751241326011291945703125 : Int) * 56480041262899769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082F02AtanValue.hi) = N3.frac (334751241326011291945703125) (242579930100885045980954624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1178086812536420774163466327234603 : Int) * 242579930100885045980954624 + (334751241326011291945703125 : Int) * 621004621058265717711243837440000) * (621004621058265717711243837440000 : Int) = (2035049990331009681544466327234603 : Int) * 621004621058265717711243837440000 * 242579930100885045980954624 := rfl
  have hBridge77 : ((q11EdgeS004G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F02AtanValue.hi)) = N3.frac (2035049990331009681544466327234603) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (621004621058265717711243837440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3603131203206 : Int) * 621004621058265717711243837440000 ≤ (2035049990327483962079790708462641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349905968309387785118793561276416 rfl
  have hInt80 : (2035049990327483962079790708462641 : Int) * 1099511627776 < ((3603131203206 : Int)+1) * 621004621058265717711243837440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271098652748877932592450276163583 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F02AtanValue.lo))) = N3.frac (3603131203206) 1099511627776 := root129_rdn_cert (3603131203206 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (621004621058265717711243837440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3603131203213 : Int)-1) * 621004621058265717711243837440000 < (2035049990331009681544466327234603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500447789646810406631291305852927 rfl
  have hInt84 : (2035049990331009681544466327234603 : Int) * 1099511627776 ≤ (3603131203213 : Int) * 621004621058265717711243837440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120556831411455311079952531587072 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F02AtanValue.hi))) = N3.frac (3603131203213) 1099511627776 := root129_rup_cert (3603131203213 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082F02.g.lo = N3.frac (1801565601603) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3603131203206 : Int) * 549755813888 = (1801565601603 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F02AtanValue.lo))) = q11EdgeS004G038082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082F02.g.hi = N3.frac (3603131203213) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3603131203213 : Int) * 1099511627776 = (3603131203213 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F02AtanValue.hi))) = q11EdgeS004G038082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082F02.l.lo = N3.frac (3201732249413) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3201732249413 : Int) * 2199023255552 = (3201732249413 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.lo) = q11EdgeS004G038082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082F02.l.hi = N3.frac (3201732249415) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3201732249415 : Int) * 2199023255552 = (3201732249415 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F02LogValue.hi) = q11EdgeS004G038082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082F02.a.lo = N3.frac (182191264081) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182191264081 : Int) * 137438953472 = (182191264081 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G038082F02AtanValue.lo = q11EdgeS004G038082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082F02.a.hi = N3.frac (728765056325) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (728765056325 : Int) * 549755813888 = (728765056325 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G038082F02AtanValue.hi = q11EdgeS004G038082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082F02_exact : edge (q11EdgeS004G038082X + frequencyEdge 2) q11EdgeS004G038082Y = q11EdgeS004G038082F02 := by
  rw [q11EdgeS004G038082F02U_exact]
  exact q11EdgeS004G038082F02AtU_exact

end Li2Lean.P0.Q11Data
end
