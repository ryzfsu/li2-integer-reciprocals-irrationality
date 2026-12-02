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
def q11EdgeS004G038082F03U : Rat := ((1457304211112308230981 : Rat) / 282400206314498845000)
def q11EdgeS004G038082F03LogArgument : Rat := ((2210158548112439715502657060728081648222361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082F03AtanArgument : Rat := ((1457304211112308230981 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082F03U_exact : q11EdgeS004G038082X + frequencyEdge 3 = q11EdgeS004G038082F03U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 2 + (7 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (1457304211112308230981 : Int) * 282400206314498845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G038082X + frequencyEdge 3) = N3.frac (1457304211112308230981) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082F03U = N3.frac (1457304211112308230981) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1457304211112308230981 : Int) * 282400206314498845000 = (1457304211112308230981 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X + frequencyEdge 3) = q11EdgeS004G038082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082F03LogArgument_exact : q11EdgeS004G038082F03U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082F03LogArgument := by
  have hBridge1 : q11EdgeS004G038082F03U = N3.frac (1457304211112308230981) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1457304211112308230981 : Int) * (1457304211112308230981 : Int) * (79749876526471513328433663506334025000000 : Int) = (2123735563725667036889757060728081648222361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082F03U * q11EdgeS004G038082F03U) = N3.frac (2123735563725667036889757060728081648222361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03U ^ 2) = (q11EdgeS004G038082F03U * q11EdgeS004G038082F03U) := pow_two q11EdgeS004G038082F03U
  have hBridge8 : (q11EdgeS004G038082F03U ^ 2) = N3.frac (2123735563725667036889757060728081648222361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2123735563725667036889757060728081648222361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (2210158548112439715502657060728081648222361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082F03U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (2210158548112439715502657060728081648222361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082F03LogArgument = N3.frac (2210158548112439715502657060728081648222361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2210158548112439715502657060728081648222361 : Int) * 79749876526471513328433663506334025000000 = (2210158548112439715502657060728081648222361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082F03U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082F03AtanArgument_exact : q11EdgeS004G038082F03U / q11EdgeS004G038082Y = q11EdgeS004G038082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G038082F03U = N3.frac (1457304211112308230981) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1457304211112308230981 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (1457304211112308230981 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082F03U / q11EdgeS004G038082Y) = N3.frac (1457304211112308230981) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082F03AtanArgument = N3.frac (1457304211112308230981) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1457304211112308230981 : Int) * 293977863770000000000 = (1457304211112308230981 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082F03U / q11EdgeS004G038082Y) = q11EdgeS004G038082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082F03LogK : Int := 5
def q11EdgeS004G038082F03LogDown : Rat := ((476116533169 : Rat) / 549755813888)
def q11EdgeS004G038082F03LogUp : Rat := ((952233066339 : Rat) / 1099511627776)
def q11EdgeS004G038082F03LogY : Rat := ((-73639280719 : Rat) / 1025872347057)
theorem q11EdgeS004G038082F03LogK_exact : logRed q11EdgeS004G038082F03LogArgument = q11EdgeS004G038082F03LogK := by
  have hBridge1 : q11EdgeS004G038082F03LogArgument = N3.frac (2210158548112439715502657060728081648222361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5725757645379785018295836265293308051241 : Int) * 2210158548112439715502657060728081648222361 + (-158681527239176940443092268701510023408670 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082F03LogArgument.num = (2210158548112439715502657060728081648222361 : Int) ∧ q11EdgeS004G038082F03LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (5725757645379785018295836265293308051241) (-158681527239176940443092268701510023408670) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2210158548112439715502657060728081648222361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2210158548112439715502657060728081648222361 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2210158548112439715502657060728081648222361 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2210158548112439715502657060728081648222361 : Int) * 1 * (2551996048847088426509877232202688800000000 : Int) = (2210158548112439715502657060728081648222361 : Int) * 79749876526471513328433663506334025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082F03LogArgument / pow2z (5 : Int)) = N3.frac (2210158548112439715502657060728081648222361) (2551996048847088426509877232202688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2210158548112439715502657060728081648222361 : Int) * 3 ≤ (4 : Int) * 2551996048847088426509877232202688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3577508551051034559531537746626510255332917 rfl
  have hBridge42 : (q11EdgeS004G038082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2551996048847088426509877232202688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2551996048847088426509877232202688799999999 rfl
  have hInt45 : (2 : Int) * 2551996048847088426509877232202688800000000 ≤ (2210158548112439715502657060728081648222361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1526483546643142293488216717778867344667083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G038082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2210158548112439715502657060728081648222361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G038082F03LogDown_exact : rdn (q11EdgeS004G038082F03LogArgument / pow2z q11EdgeS004G038082F03LogK) = q11EdgeS004G038082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogArgument = N3.frac (2210158548112439715502657060728081648222361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2551996048847088426509877232202688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2210158548112439715502657060728081648222361 : Int) * 1 * (2551996048847088426509877232202688800000000 : Int) = (2210158548112439715502657060728081648222361 : Int) * 79749876526471513328433663506334025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F03LogArgument / pow2z q11EdgeS004G038082F03LogK) = N3.frac (2210158548112439715502657060728081648222361) (2551996048847088426509877232202688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2551996048847088426509877232202688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (952233066338 : Int) * 2551996048847088426509877232202688800000000 ≤ (2210158548112439715502657060728081648222361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2025961808064842629933942798431545511899136 rfl
  have hInt18 : (2210158548112439715502657060728081648222361 : Int) * 1099511627776 < ((952233066338 : Int)+1) * 2551996048847088426509877232202688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526034240782245796575934433771143288100863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082F03LogArgument / pow2z q11EdgeS004G038082F03LogK)) = N3.frac (952233066338) 1099511627776 := root129_rdn_cert (952233066338 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F03LogDown = N3.frac (476116533169) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (952233066338 : Int) * 549755813888 = (476116533169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082F03LogArgument / pow2z q11EdgeS004G038082F03LogK)) = q11EdgeS004G038082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F03LogUp_exact : rup (q11EdgeS004G038082F03LogArgument / pow2z q11EdgeS004G038082F03LogK) = q11EdgeS004G038082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogArgument = N3.frac (2210158548112439715502657060728081648222361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2551996048847088426509877232202688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2210158548112439715502657060728081648222361 : Int) * 1 * (2551996048847088426509877232202688800000000 : Int) = (2210158548112439715502657060728081648222361 : Int) * 79749876526471513328433663506334025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F03LogArgument / pow2z q11EdgeS004G038082F03LogK) = N3.frac (2210158548112439715502657060728081648222361) (2551996048847088426509877232202688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2551996048847088426509877232202688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((952233066339 : Int)-1) * 2551996048847088426509877232202688800000000 < (2210158548112439715502657060728081648222361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2025961808064842629933942798431545511899135 rfl
  have hInt18 : (2210158548112439715502657060728081648222361 : Int) * 1099511627776 ≤ (952233066339 : Int) * 2551996048847088426509877232202688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526034240782245796575934433771143288100864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082F03LogArgument / pow2z q11EdgeS004G038082F03LogK)) = N3.frac (952233066339) 1099511627776 := root129_rup_cert (952233066339 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F03LogUp = N3.frac (952233066339) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (952233066339 : Int) * 1099511627776 = (952233066339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082F03LogArgument / pow2z q11EdgeS004G038082F03LogK)) = q11EdgeS004G038082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F03LogY_exact : logCoordinate q11EdgeS004G038082F03LogDown = q11EdgeS004G038082F03LogY := by
  have hBridge1 : q11EdgeS004G038082F03LogDown = N3.frac (476116533169) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476116533169 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-73639280719 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082F03LogDown - (1 : Rat)) = N3.frac (-73639280719) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((476116533169 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1025872347057 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082F03LogDown + (1 : Rat)) = N3.frac (1025872347057) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-73639280719 : Int) * 549755813888 * (1025872347057 : Int) = (-73639280719 : Int) * 549755813888 * (1025872347057 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082F03LogDown - (1 : Rat)) / (q11EdgeS004G038082F03LogDown + (1 : Rat))) = N3.frac (-73639280719) (1025872347057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082F03LogDown = ((q11EdgeS004G038082F03LogDown - (1 : Rat)) / (q11EdgeS004G038082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082F03LogDown = N3.frac (-73639280719) (1025872347057) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt23 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-73639280719 : Int) * 1025872347057 = (-73639280719 : Int) * 1025872347057 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082F03LogDown = q11EdgeS004G038082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082F03LogH0 : Rat := ((2048968517890026879092894868054456601108068185118991877261842009480388641519810953470949253671991257101199988661784599876 : Rat) / 2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555)
def q11EdgeS004G038082F03LogH1 : Rat := ((649868263865047859134579935631803661258646239151855642544183262404707367295150380685126256730761 : Rat) / 1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195)
def q11EdgeS004G038082F03LogH2 : Rat := ((370720223624289126617389267290807811680106701015299176209522220141807136 : Rat) / 1846776739526859501145595150092638447108565533111144326122637290018422555)
def q11EdgeS004G038082F03LogH3 : Rat := ((151016806614770078606703569430101105383263061575 : Rat) / 1052880299414840824806800989257559616349940862717)
def q11EdgeS004G038082F03LogH4 : Rat := ((143522956666690389982548 : Rat) / 1286283866335401824685971)
def q11EdgeS004G038082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F03LogP1 : Rat := ((5422743664811685156961 : Rat) / 1052414072456237856561249)
def q11EdgeS004G038082F03LogP2 : Rat := ((29406148854255265980805049284238803206755521 : Rat) / 1107575379903923465056504936751458817199288440001)
def q11EdgeS004G038082F03LogP3 : Rat := ((159462007405922137584430042505704255193795097184051089198438331681 : Rat) / 1165627916116952879943843172655873097785406297522098886357924315518121249)
def q11EdgeS004G038082F03LogP4 : Rat := ((864721590438618292173896332735221170150957915483898458734239059259750648110571463981441 : Rat) / 1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001)
def q11EdgeS004G038082F03LogP5 : Rat := ((4689163526376902004663232569851891192817903237667988224814513811208020169461642663005914073165007496075960801 : Rat) / 1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249)
def q11EdgeS004G038082F03LogP6 : Rat := ((25428131805926366654659474839222771866676566787194262587096963454832451957893613214118934978574826218406639243840272698338568285761 : Rat) / 1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001)
theorem q11EdgeS004G038082F03LogH6_exact : hsum (q11EdgeS004G038082F03LogY ^ 2) 6 0 = q11EdgeS004G038082F03LogH6 := by
  have hBridge1 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt2 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge6 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge8 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082F03LogH5_exact : hsum (q11EdgeS004G038082F03LogY ^ 2) 5 1 = q11EdgeS004G038082F03LogH5 := by
  have hBridge1 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt2 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge6 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge8 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5422743664811685156961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1052414072456237856561249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH6)) = q11EdgeS004G038082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 5 0 q11EdgeS004G038082F03LogH6 q11EdgeS004G038082F03LogH5 q11EdgeS004G038082F03LogH6_exact hBridge32
theorem q11EdgeS004G038082F03LogH4_exact : hsum (q11EdgeS004G038082F03LogY ^ 2) 4 2 = q11EdgeS004G038082F03LogH4 := by
  have hBridge1 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt2 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge6 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge8 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogH4 = N3.frac (143522956666690389982548) (1286283866335401824685971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11576554797018616422173739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5422743664811685156961 : Int) * (1 : Int) * (11576554797018616422173739 : Int) = (5422743664811685156961 : Int) * 1052414072456237856561249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH5) = N3.frac (5422743664811685156961) (11576554797018616422173739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11576554797018616422173739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1286283866335401824685971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11576554797018616422173739 + (5422743664811685156961 : Int) * 9) * (1286283866335401824685971 : Int) = (143522956666690389982548 : Int) * 9 * 11576554797018616422173739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH5)) = N3.frac (143522956666690389982548) (1286283866335401824685971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1286283866335401824685971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1286283866335401824685971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143522956666690389982548 : Int) * 1286283866335401824685971 = (143522956666690389982548 : Int) * 1286283866335401824685971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH5)) = q11EdgeS004G038082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 4 1 q11EdgeS004G038082F03LogH5 q11EdgeS004G038082F03LogH4 q11EdgeS004G038082F03LogH5_exact hBridge32
theorem q11EdgeS004G038082F03LogH3_exact : hsum (q11EdgeS004G038082F03LogY ^ 2) 3 3 = q11EdgeS004G038082F03LogH3 := by
  have hBridge1 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt2 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge6 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge8 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogH3 = N3.frac (151016806614770078606703569430101105383263061575) (1052880299414840824806800989257559616349940862717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F03LogH4 = N3.frac (143522956666690389982548) (1286283866335401824685971) := rfl
  have hInt19 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1286283866335401824685971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150411471344977260686685855608222802335705837531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5422743664811685156961 : Int) * (143522956666690389982548 : Int) * (150411471344977260686685855608222802335705837531 : Int) = (86476467113259702859673403125471863936746292 : Int) * 1052414072456237856561249 * 1286283866335401824685971 := rfl
  have hBridge23 : ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH4) = N3.frac (86476467113259702859673403125471863936746292) (150411471344977260686685855608222802335705837531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150411471344977260686685855608222802335705837531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1052880299414840824806800989257559616349940862717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150411471344977260686685855608222802335705837531 + (86476467113259702859673403125471863936746292 : Int) * 7) * (1052880299414840824806800989257559616349940862717 : Int) = (151016806614770078606703569430101105383263061575 : Int) * 7 * 150411471344977260686685855608222802335705837531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH4)) = N3.frac (151016806614770078606703569430101105383263061575) (1052880299414840824806800989257559616349940862717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1052880299414840824806800989257559616349940862717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1052880299414840824806800989257559616349940862717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151016806614770078606703569430101105383263061575 : Int) * 1052880299414840824806800989257559616349940862717 = (151016806614770078606703569430101105383263061575 : Int) * 1052880299414840824806800989257559616349940862717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH4)) = q11EdgeS004G038082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 3 2 q11EdgeS004G038082F03LogH4 q11EdgeS004G038082F03LogH3 q11EdgeS004G038082F03LogH4_exact hBridge32
theorem q11EdgeS004G038082F03LogH2_exact : hsum (q11EdgeS004G038082F03LogY ^ 2) 2 4 = q11EdgeS004G038082F03LogH2 := by
  have hBridge1 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt2 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge6 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge8 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogH2 = N3.frac (370720223624289126617389267290807811680106701015299176209522220141807136) (1846776739526859501145595150092638447108565533111144326122637290018422555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F03LogH3 = N3.frac (151016806614770078606703569430101105383263061575) (1052880299414840824806800989257559616349940862717) := rfl
  have hInt19 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1052880299414840824806800989257559616349940862717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (369355347905371900229119030018527689421713106622228865224527458003684511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5422743664811685156961 : Int) * (151016806614770078606703569430101105383263061575 : Int) * (369355347905371900229119030018527689421713106622228865224527458003684511 : Int) = (272975143783445277654047454456024451678718878614062196998952427624525 : Int) * 1052414072456237856561249 * 1052880299414840824806800989257559616349940862717 := rfl
  have hBridge23 : ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH3) = N3.frac (272975143783445277654047454456024451678718878614062196998952427624525) (369355347905371900229119030018527689421713106622228865224527458003684511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (369355347905371900229119030018527689421713106622228865224527458003684511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1846776739526859501145595150092638447108565533111144326122637290018422555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 369355347905371900229119030018527689421713106622228865224527458003684511 + (272975143783445277654047454456024451678718878614062196998952427624525 : Int) * 5) * (1846776739526859501145595150092638447108565533111144326122637290018422555 : Int) = (370720223624289126617389267290807811680106701015299176209522220141807136 : Int) * 5 * 369355347905371900229119030018527689421713106622228865224527458003684511 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH3)) = N3.frac (370720223624289126617389267290807811680106701015299176209522220141807136) (1846776739526859501145595150092638447108565533111144326122637290018422555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1846776739526859501145595150092638447108565533111144326122637290018422555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1846776739526859501145595150092638447108565533111144326122637290018422555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (370720223624289126617389267290807811680106701015299176209522220141807136 : Int) * 1846776739526859501145595150092638447108565533111144326122637290018422555 = (370720223624289126617389267290807811680106701015299176209522220141807136 : Int) * 1846776739526859501145595150092638447108565533111144326122637290018422555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH3)) = q11EdgeS004G038082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 2 3 q11EdgeS004G038082F03LogH3 q11EdgeS004G038082F03LogH2 q11EdgeS004G038082F03LogH3_exact hBridge32
theorem q11EdgeS004G038082F03LogH1_exact : hsum (q11EdgeS004G038082F03LogY ^ 2) 1 5 = q11EdgeS004G038082F03LogH1 := by
  have hBridge1 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt2 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge6 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge8 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogH1 = N3.frac (649868263865047859134579935631803661258646239151855642544183262404707367295150380685126256730761) (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F03LogH2 = N3.frac (370720223624289126617389267290807811680106701015299176209522220141807136) (1846776739526859501145595150092638447108565533111144326122637290018422555) := rfl
  have hInt19 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1846776739526859501145595150092638447108565533111144326122637290018422555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5422743664811685156961 : Int) * (370720223624289126617389267290807811680106701015299176209522220141807136 : Int) * (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 : Int) = (2010320744076185080769639541453311716642979929630708311589437165645197868532606224862349873696 : Int) * 1052414072456237856561249 * 1846776739526859501145595150092638447108565533111144326122637290018422555 := rfl
  have hBridge23 : ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH2) = N3.frac (2010320744076185080769639541453311716642979929630708311589437165645197868532606224862349873696) (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 + (2010320744076185080769639541453311716642979929630708311589437165645197868532606224862349873696 : Int) * 3) * (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 : Int) = (649868263865047859134579935631803661258646239151855642544183262404707367295150380685126256730761 : Int) * 3 * 1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH2)) = N3.frac (649868263865047859134579935631803661258646239151855642544183262404707367295150380685126256730761) (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (649868263865047859134579935631803661258646239151855642544183262404707367295150380685126256730761 : Int) * 1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 = (649868263865047859134579935631803661258646239151855642544183262404707367295150380685126256730761 : Int) * 1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH2)) = q11EdgeS004G038082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 1 4 q11EdgeS004G038082F03LogH2 q11EdgeS004G038082F03LogH1 q11EdgeS004G038082F03LogH2_exact hBridge32
theorem q11EdgeS004G038082F03LogH0_exact : hsum (q11EdgeS004G038082F03LogY ^ 2) 0 6 = q11EdgeS004G038082F03LogH0 := by
  have hBridge1 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt2 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge6 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge8 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F03LogH0 = N3.frac (2048968517890026879092894868054456601108068185118991877261842009480388641519810953470949253671991257101199988661784599876) (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F03LogH1 = N3.frac (649868263865047859134579935631803661258646239151855642544183262404707367295150380685126256730761) (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195) := rfl
  have hInt19 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5422743664811685156961 : Int) * (649868263865047859134579935631803661258646239151855642544183262404707367295150380685126256730761 : Int) * (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 : Int) = (3524069010836356852938081805312319673658427990070412666893464916992865180496411494515693602487277175060914125001977321 : Int) * 1052414072456237856561249 * 1943573829362915022161430888271051048626009777666674802697781475717186508279853323380791720571195 := rfl
  have hBridge23 : ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH1) = N3.frac (3524069010836356852938081805312319673658427990070412666893464916992865180496411494515693602487277175060914125001977321) (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 + (3524069010836356852938081805312319673658427990070412666893464916992865180496411494515693602487277175060914125001977321 : Int) * 1) * (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 : Int) = (2048968517890026879092894868054456601108068185118991877261842009480388641519810953470949253671991257101199988661784599876 : Int) * 1 * 2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH1)) = N3.frac (2048968517890026879092894868054456601108068185118991877261842009480388641519810953470949253671991257101199988661784599876) (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2048968517890026879092894868054456601108068185118991877261842009480388641519810953470949253671991257101199988661784599876 : Int) * 2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 = (2048968517890026879092894868054456601108068185118991877261842009480388641519810953470949253671991257101199988661784599876 : Int) * 2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F03LogY ^ 2) * q11EdgeS004G038082F03LogH1)) = q11EdgeS004G038082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 0 5 q11EdgeS004G038082F03LogH1 q11EdgeS004G038082F03LogH0 q11EdgeS004G038082F03LogH1_exact hBridge32
theorem q11EdgeS004G038082F03LogP0_exact : (q11EdgeS004G038082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F03LogP0 := by
  have hBridge1 : q11EdgeS004G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082F03LogP1_exact : (q11EdgeS004G038082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F03LogP1 := by
  have hBridge1 : q11EdgeS004G038082F03LogP1 = N3.frac (5422743664811685156961) (1052414072456237856561249) := rfl
  have hBridge2 : q11EdgeS004G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt4 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge8 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge10 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5422743664811685156961 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1 * 1052414072456237856561249 := rfl
  have hBridge15 : (q11EdgeS004G038082F03LogP0 * (q11EdgeS004G038082F03LogY ^ 2)) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5422743664811685156961 : Int) * 1052414072456237856561249 = (5422743664811685156961 : Int) * 1052414072456237856561249 := rfl
  have hBridge19 : (q11EdgeS004G038082F03LogP0 * (q11EdgeS004G038082F03LogY ^ 2)) = q11EdgeS004G038082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 0 q11EdgeS004G038082F03LogP0 q11EdgeS004G038082F03LogP1 q11EdgeS004G038082F03LogP0_exact hBridge19
theorem q11EdgeS004G038082F03LogP2_exact : (q11EdgeS004G038082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F03LogP2 := by
  have hBridge1 : q11EdgeS004G038082F03LogP2 = N3.frac (29406148854255265980805049284238803206755521) (1107575379903923465056504936751458817199288440001) := rfl
  have hBridge2 : q11EdgeS004G038082F03LogP1 = N3.frac (5422743664811685156961) (1052414072456237856561249) := rfl
  have hBridge3 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt4 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge8 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge10 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge9.trans hBridge8
  have hInt11 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1107575379903923465056504936751458817199288440001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5422743664811685156961 : Int) * (5422743664811685156961 : Int) * (1107575379903923465056504936751458817199288440001 : Int) = (29406148854255265980805049284238803206755521 : Int) * 1052414072456237856561249 * 1052414072456237856561249 := rfl
  have hBridge15 : (q11EdgeS004G038082F03LogP1 * (q11EdgeS004G038082F03LogY ^ 2)) = N3.frac (29406148854255265980805049284238803206755521) (1107575379903923465056504936751458817199288440001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1107575379903923465056504936751458817199288440001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1107575379903923465056504936751458817199288440001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29406148854255265980805049284238803206755521 : Int) * 1107575379903923465056504936751458817199288440001 = (29406148854255265980805049284238803206755521 : Int) * 1107575379903923465056504936751458817199288440001 := rfl
  have hBridge19 : (q11EdgeS004G038082F03LogP1 * (q11EdgeS004G038082F03LogY ^ 2)) = q11EdgeS004G038082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 1 q11EdgeS004G038082F03LogP1 q11EdgeS004G038082F03LogP2 q11EdgeS004G038082F03LogP1_exact hBridge19
theorem q11EdgeS004G038082F03LogP3_exact : (q11EdgeS004G038082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F03LogP3 := by
  have hBridge1 : q11EdgeS004G038082F03LogP3 = N3.frac (159462007405922137584430042505704255193795097184051089198438331681) (1165627916116952879943843172655873097785406297522098886357924315518121249) := rfl
  have hBridge2 : q11EdgeS004G038082F03LogP2 = N3.frac (29406148854255265980805049284238803206755521) (1107575379903923465056504936751458817199288440001) := rfl
  have hBridge3 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt4 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge8 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge10 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge9.trans hBridge8
  have hInt11 : (1107575379903923465056504936751458817199288440001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1165627916116952879943843172655873097785406297522098886357924315518121249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29406148854255265980805049284238803206755521 : Int) * (5422743664811685156961 : Int) * (1165627916116952879943843172655873097785406297522098886357924315518121249 : Int) = (159462007405922137584430042505704255193795097184051089198438331681 : Int) * 1107575379903923465056504936751458817199288440001 * 1052414072456237856561249 := rfl
  have hBridge15 : (q11EdgeS004G038082F03LogP2 * (q11EdgeS004G038082F03LogY ^ 2)) = N3.frac (159462007405922137584430042505704255193795097184051089198438331681) (1165627916116952879943843172655873097785406297522098886357924315518121249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1165627916116952879943843172655873097785406297522098886357924315518121249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1165627916116952879943843172655873097785406297522098886357924315518121249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159462007405922137584430042505704255193795097184051089198438331681 : Int) * 1165627916116952879943843172655873097785406297522098886357924315518121249 = (159462007405922137584430042505704255193795097184051089198438331681 : Int) * 1165627916116952879943843172655873097785406297522098886357924315518121249 := rfl
  have hBridge19 : (q11EdgeS004G038082F03LogP2 * (q11EdgeS004G038082F03LogY ^ 2)) = q11EdgeS004G038082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 2 q11EdgeS004G038082F03LogP2 q11EdgeS004G038082F03LogP3 q11EdgeS004G038082F03LogP2_exact hBridge19
theorem q11EdgeS004G038082F03LogP4_exact : (q11EdgeS004G038082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F03LogP4 := by
  have hBridge1 : q11EdgeS004G038082F03LogP4 = N3.frac (864721590438618292173896332735221170150957915483898458734239059259750648110571463981441) (1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001) := rfl
  have hBridge2 : q11EdgeS004G038082F03LogP3 = N3.frac (159462007405922137584430042505704255193795097184051089198438331681) (1165627916116952879943843172655873097785406297522098886357924315518121249) := rfl
  have hBridge3 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt4 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge8 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge10 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge9.trans hBridge8
  have hInt11 : (1165627916116952879943843172655873097785406297522098886357924315518121249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159462007405922137584430042505704255193795097184051089198438331681 : Int) * (5422743664811685156961 : Int) * (1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001 : Int) = (864721590438618292173896332735221170150957915483898458734239059259750648110571463981441 : Int) * 1165627916116952879943843172655873097785406297522098886357924315518121249 * 1052414072456237856561249 := rfl
  have hBridge15 : (q11EdgeS004G038082F03LogP3 * (q11EdgeS004G038082F03LogY ^ 2)) = N3.frac (864721590438618292173896332735221170150957915483898458734239059259750648110571463981441) (1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (864721590438618292173896332735221170150957915483898458734239059259750648110571463981441 : Int) * 1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001 = (864721590438618292173896332735221170150957915483898458734239059259750648110571463981441 : Int) * 1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001 := rfl
  have hBridge19 : (q11EdgeS004G038082F03LogP3 * (q11EdgeS004G038082F03LogY ^ 2)) = q11EdgeS004G038082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 3 q11EdgeS004G038082F03LogP3 q11EdgeS004G038082F03LogP4 q11EdgeS004G038082F03LogP3_exact hBridge19
theorem q11EdgeS004G038082F03LogP5_exact : (q11EdgeS004G038082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F03LogP5 := by
  have hBridge1 : q11EdgeS004G038082F03LogP5 = N3.frac (4689163526376902004663232569851891192817903237667988224814513811208020169461642663005914073165007496075960801) (1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249) := rfl
  have hBridge2 : q11EdgeS004G038082F03LogP4 = N3.frac (864721590438618292173896332735221170150957915483898458734239059259750648110571463981441) (1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001) := rfl
  have hBridge3 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt4 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge8 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge10 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge9.trans hBridge8
  have hInt11 : (1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (864721590438618292173896332735221170150957915483898458734239059259750648110571463981441 : Int) * (5422743664811685156961 : Int) * (1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249 : Int) = (4689163526376902004663232569851891192817903237667988224814513811208020169461642663005914073165007496075960801 : Int) * 1226723222169320390610981054155494557963949028501303836507950385972146289641569759952032176880001 * 1052414072456237856561249 := rfl
  have hBridge15 : (q11EdgeS004G038082F03LogP4 * (q11EdgeS004G038082F03LogY ^ 2)) = N3.frac (4689163526376902004663232569851891192817903237667988224814513811208020169461642663005914073165007496075960801) (1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4689163526376902004663232569851891192817903237667988224814513811208020169461642663005914073165007496075960801 : Int) * 1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249 = (4689163526376902004663232569851891192817903237667988224814513811208020169461642663005914073165007496075960801 : Int) * 1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249 := rfl
  have hBridge19 : (q11EdgeS004G038082F03LogP4 * (q11EdgeS004G038082F03LogY ^ 2)) = q11EdgeS004G038082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 4 q11EdgeS004G038082F03LogP4 q11EdgeS004G038082F03LogP5 q11EdgeS004G038082F03LogP4_exact hBridge19
theorem q11EdgeS004G038082F03LogP6_exact : (q11EdgeS004G038082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F03LogP6 := by
  have hBridge1 : q11EdgeS004G038082F03LogP6 = N3.frac (25428131805926366654659474839222771866676566787194262587096963454832451957893613214118934978574826218406639243840272698338568285761) (1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001) := rfl
  have hBridge2 : q11EdgeS004G038082F03LogP5 = N3.frac (4689163526376902004663232569851891192817903237667988224814513811208020169461642663005914073165007496075960801) (1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249) := rfl
  have hBridge3 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hInt4 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge8 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge10 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge9.trans hBridge8
  have hInt11 : (1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4689163526376902004663232569851891192817903237667988224814513811208020169461642663005914073165007496075960801 : Int) * (5422743664811685156961 : Int) * (1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001 : Int) = (25428131805926366654659474839222771866676566787194262587096963454832451957893613214118934978574826218406639243840272698338568285761 : Int) * 1291020782019852719231972724827381975035224859694358223107980509945208243247930996624086636615297317200134532759579681249 * 1052414072456237856561249 := rfl
  have hBridge15 : (q11EdgeS004G038082F03LogP5 * (q11EdgeS004G038082F03LogY ^ 2)) = N3.frac (25428131805926366654659474839222771866676566787194262587096963454832451957893613214118934978574826218406639243840272698338568285761) (1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25428131805926366654659474839222771866676566787194262587096963454832451957893613214118934978574826218406639243840272698338568285761 : Int) * 1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001 = (25428131805926366654659474839222771866676566787194262587096963454832451957893613214118934978574826218406639243840272698338568285761 : Int) * 1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001 := rfl
  have hBridge19 : (q11EdgeS004G038082F03LogP5 * (q11EdgeS004G038082F03LogY ^ 2)) = q11EdgeS004G038082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03LogY ^ 2) 5 q11EdgeS004G038082F03LogP5 q11EdgeS004G038082F03LogP6 q11EdgeS004G038082F03LogP5_exact hBridge19
def q11EdgeS004G038082F03LogPositive : QI := ⟨((913123609539 : Rat) / 274877906944), ((1826247219079 : Rat) / 549755813888)⟩
theorem q11EdgeS004G038082F03LogPositive_exact : logPos q11EdgeS004G038082F03LogArgument q11EdgeS004G038082F03LogK = q11EdgeS004G038082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082F03LogArgument q11EdgeS004G038082F03LogK q11EdgeS004G038082F03LogDown q11EdgeS004G038082F03LogUp q11EdgeS004G038082F03LogY q11EdgeS004G038082F03LogH0 q11EdgeS004G038082F03LogP6 q11EdgeS004G038082F03LogPositive
    q11EdgeS004G038082F03LogDown_exact q11EdgeS004G038082F03LogUp_exact q11EdgeS004G038082F03LogY_exact q11EdgeS004G038082F03LogH0_exact q11EdgeS004G038082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F03LogDown = N3.frac (476116533169) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082F03LogUp = N3.frac (952233066339) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082F03LogY = N3.frac (-73639280719) (1025872347057) := rfl
  have hBridge7 : q11EdgeS004G038082F03LogH0 = N3.frac (2048968517890026879092894868054456601108068185118991877261842009480388641519810953470949253671991257101199988661784599876) (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555) := rfl
  have hBridge8 : q11EdgeS004G038082F03LogP6 = N3.frac (25428131805926366654659474839222771866676566787194262587096963454832451957893613214118934978574826218406639243840272698338568285761) (1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (476116533169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476116533168 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1025872347057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025872347056 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-73639280719 : Int) * 1 < (0 : Int) * 1025872347057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73639280718 rfl
  have hBridge16 : q11EdgeS004G038082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082F03LogY) = N3.frac (73639280719) (1025872347057) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-73639280719) (1025872347057))
  have hInt18 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-73639280719 : Int) * (2048968517890026879092894868054456601108068185118991877261842009480388641519810953470949253671991257101199988661784599876 : Int) * (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 : Int) = (-150884567873297062919977157267016595027999639539770301267965576803153398498096417602458279502555305729388968156824773297779856590844 : Int) * 1025872347057 * 2045444448879190522239956786249144281434409757128921464594948544563395776339314541976433560069503979926139074536782622555 := rfl
  have hBridge22 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0) = N3.frac (-150884567873297062919977157267016595027999639539770301267965576803153398498096417602458279502555305729388968156824773297779856590844) (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-150884567873297062919977157267016595027999639539770301267965576803153398498096417602458279502555305729388968156824773297779856590844 : Int) * (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 : Int) = (-301769135746594125839954314534033190055999279079540602535931153606306796996192835204916559005110611458777936313649546595559713181688 : Int) * 1 * 2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) = N3.frac (-301769135746594125839954314534033190055999279079540602535931153606306796996192835204916559005110611458777936313649546595559713181688) (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1393840897662923171282333215329319048289994182738284334593782214426628859989626931568888060714906587545691670850701213407089339263550580985520541355835587057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73639280719 : Int) * (25428131805926366654659474839222771866676566787194262587096963454832451957893613214118934978574826218406639243840272698338568285761 : Int) * (1393840897662923171282333215329319048289994182738284334593782214426628859989626931568888060714906587545691670850701213407089339263550580985520541355835587057 : Int) = (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159 : Int) * 1025872347057 * 1358688438831150139451958204874546082888171520246328033579153992453426646872841005331373966171463896057155568084966955470772839538988498665320001 := rfl
  have hBridge32 : ((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) = N3.frac (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159) (1393840897662923171282333215329319048289994182738284334593782214426628859989626931568888060714906587545691670850701213407089339263550580985520541355835587057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1025872347057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-73639280719 : Int) * (-73639280719 : Int) * (1052414072456237856561249 : Int) = (5422743664811685156961 : Int) * 1025872347057 * 1025872347057 := rfl
  have hBridge37 : (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) = N3.frac (5422743664811685156961) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082F03LogY ^ 2) = (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogY) := pow_two q11EdgeS004G038082F03LogY
  have hBridge39 : (q11EdgeS004G038082F03LogY ^ 2) = N3.frac (5422743664811685156961) (1052414072456237856561249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1052414072456237856561249 - (5422743664811685156961 : Int) * 1) * (1052414072456237856561249 : Int) = (1046991328791426171404288 : Int) * 1 * 1052414072456237856561249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2)) = N3.frac (1046991328791426171404288) (1052414072456237856561249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1393840897662923171282333215329319048289994182738284334593782214426628859989626931568888060714906587545691670850701213407089339263550580985520541355835587057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1052414072456237856561249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1386658893834414550798916880910238788825691960080655266453500711712158413700586061307264710161936941592286223519678397973047383750650163904895117045828419584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1046991328791426171404288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159 : Int) * 1052414072456237856561249 * (1386658893834414550798916880910238788825691960080655266453500711712158413700586061307264710161936941592286223519678397973047383750650163904895117045828419584 : Int) = (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159 : Int) * 1393840897662923171282333215329319048289994182738284334593782214426628859989626931568888060714906587545691670850701213407089339263550580985520541355835587057 * (1046991328791426171404288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))) = N3.frac (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159) (1386658893834414550798916880910238788825691960080655266453500711712158413700586061307264710161936941592286223519678397973047383750650163904895117045828419584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1386658893834414550798916880910238788825691960080655266453500711712158413700586061307264710161936941592286223519678397973047383750650163904895117045828419584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159 : Int) * (693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792 : Int) = (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159 : Int) * 1 * 1386658893834414550798916880910238788825691960080655266453500711712158413700586061307264710161936941592286223519678397973047383750650163904895117045828419584 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2)))) = N3.frac (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159) (693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G038082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G038082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G038082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((952233066339 : Int) * 549755813888 - (476116533169 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G038082F03LogUp - q11EdgeS004G038082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (952233066338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (476116533169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (952233066338 : Int) = (1 : Int) * 1099511627776 * (476116533169 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082F03LogUp - q11EdgeS004G038082F03LogDown) / q11EdgeS004G038082F03LogDown) = N3.frac (1) (952233066338) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-301769135746594125839954314534033190055999279079540602535931153606306796996192835204916559005110611458777936313649546595559713181688 : Int) * 693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792 - (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159 : Int) * 2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635) * (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) = (-38387884713464092831707253067707809673338152930342168639755418252301549796104909360583910504618091809061698797765397441161114720703079455855577973635196525711 : Int) * 2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 * 693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) = N3.frac (-38387884713464092831707253067707809673338152930342168639755418252301549796104909360583910504618091809061698797765397441161114720703079455855577973635196525711) (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38387884713464092831707253067707809673338152930342168639755418252301549796104909360583910504618091809061698797765397441161114720703079455855577973635196525711 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920) * (5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 : Int) = (16912982303552517829168903484148718382718953828376462972213664316474468749428016858091131847305480996768078662474257376275278647832744936410904984634331388620219298354442989 : Int) * 266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) + ((q11EdgeS004G038082F03LogK : Rat) * L2.lo)) = N3.frac (16912982303552517829168903484148718382718953828376462972213664316474468749428016858091131847305480996768078662474257376275278647832744936410904984634331388620219298354442989) (5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-301769135746594125839954314534033190055999279079540602535931153606306796996192835204916559005110611458777936313649546595559713181688 : Int) * 693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792 + (1872509336216344141926189997038643089267491343221350237037432479122891006838408951411712107140579878443887712170515732830465434899704889542159 : Int) * 2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635) * (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) = (-38387884713462650999518366482718526507040433175163432671421137812619030973095984734508644929725504790739200551258995647622743423588799997470705200870249063281 : Int) * 2098364897546407034096574025255664507552947688147308000619045791237396982403213236799934843850724243936630905899247054077909596070635 * 693329446917207275399458440455119394412845980040327633226750355856079206850293030653632355080968470796143111759839198986523691875325081952447558522914209792 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) = N3.frac (-38387884713462650999518366482718526507040433175163432671421137812619030973095984734508644929725504790739200551258995647622743423588799997470705200870249063281) (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (952233066338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38387884713462650999518366482718526507040433175163432671421137812619030973095984734508644929725504790739200551258995647622743423588799997470705200870249063281 : Int) * 952233066338 + (1 : Int) * 266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920) * (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) = (-38387884713182329042111800242531513183569044224765845619890266361684912354084640298154521938879947568931514952274012106239804664536740025408777363977888195441 : Int) * 266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 * 952233066338 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) + ((q11EdgeS004G038082F03LogUp - q11EdgeS004G038082F03LogDown) / q11EdgeS004G038082F03LogDown)) = N3.frac (-38387884713182329042111800242531513183569044224765845619890266361684912354084640298154521938879947568931514952274012106239804664536740025408777363977888195441) (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38387884713182329042111800242531513183569044224765845619890266361684912354084640298154521938879947568931514952274012106239804664536740025408777363977888195441 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920) * (5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 : Int) = (16912982303557892046982969646458210884834452680218435854562867052417199998969905352534116257380191047811368345416118522080711645465802147113722114084505894102482130045357331 : Int) * 266931837063124801028791499575220966848945702315526138792298887004590494637362816801648456706172861256515098027538091609811621372000156551692310031321970769920 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) + ((q11EdgeS004G038082F03LogUp - q11EdgeS004G038082F03LogDown) / q11EdgeS004G038082F03LogDown)) + ((q11EdgeS004G038082F03LogK : Rat) * L2.hi)) = N3.frac (16912982303557892046982969646458210884834452680218435854562867052417199998969905352534116257380191047811368345416118522080711645465802147113722114084505894102482130045357331) (5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3652494438156 : Int) * 5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 ≤ (16912982303552517829168903484148718382718953828376462972213664316474468749428016858091131847305480996768078662474257376275278647832744936410904984634331388620219298354442989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4011554581913753871446486147381637524593263516017555213540014701971079993653605494128501080795496513198252282780486788081502957884053563306932608366092999782209037180862464 rfl
  have hInt115 : (16912982303552517829168903484148718382718953828376462972213664316474468749428016858091131847305480996768078662474257376275278647832744936410904984634331388620219298354442989 : Int) * 1099511627776 < ((3652494438156 : Int)+1) * 5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079766162851047173566779454257556331625946199168108749630969318349631039926465321942979798152197526270800948030405156990892774461530477367130311848025400217790962819137535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) + ((q11EdgeS004G038082F03LogK : Rat) * L2.lo))) = N3.frac (3652494438156) 1099511627776 := root129_rdn_cert (3652494438156 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3652494438158 : Int)-1) * 5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 < (16912982303557892046982969646458210884834452680218435854562867052417199998969905352534116257380191047811368345416118522080711645465802147113722114084505894102482130045357331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4829248813915615456704741043221709815400713591854330302594168780754641782165253822692562195683288807041887847469704655034996112727140513249948098210616568122555719384825855 rfl
  have hInt119 : (16912982303557892046982969646458210884834452680218435854562867052417199998969905352534116257380191047811368345416118522080711645465802147113722114084505894102482130045357331 : Int) * 1099511627776 ≤ (3652494438158 : Int) * 5091320744764801045013265601639193856219209715185663963170984020320711033580070816071480878947694039469053230810891945072395732345584040674062920214118400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262071930849185588308524558417484040818496123331333660576815239566069251414816993378918683264405232427165383341187290037399619618443527424114822003501831877444280615174144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) + ((q11EdgeS004G038082F03LogUp - q11EdgeS004G038082F03LogDown) / q11EdgeS004G038082F03LogDown)) + ((q11EdgeS004G038082F03LogK : Rat) * L2.hi))) = N3.frac (3652494438158) 1099511627776 := root129_rup_cert (3652494438158 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082F03LogPositive.lo = N3.frac (913123609539) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G038082F03LogPositive.hi = N3.frac (1826247219079) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3652494438156 : Int) * 274877906944 = (913123609539 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) + ((q11EdgeS004G038082F03LogK : Rat) * L2.lo))) = q11EdgeS004G038082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3652494438158 : Int) * 549755813888 = (1826247219079 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082F03LogY * q11EdgeS004G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F03LogY) * q11EdgeS004G038082F03LogP6) / ((1 : Rat) - (q11EdgeS004G038082F03LogY ^ 2))))) + ((q11EdgeS004G038082F03LogUp - q11EdgeS004G038082F03LogDown) / q11EdgeS004G038082F03LogDown)) + ((q11EdgeS004G038082F03LogK : Rat) * L2.hi))) = q11EdgeS004G038082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082F03LogValue : QI := ⟨((913123609539 : Rat) / 274877906944), ((1826247219079 : Rat) / 549755813888)⟩
theorem q11EdgeS004G038082F03LogValue_exact : logI q11EdgeS004G038082F03LogArgument = q11EdgeS004G038082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082F03LogArgument q11EdgeS004G038082F03LogK q11EdgeS004G038082F03LogPositive q11EdgeS004G038082F03LogValue q11EdgeS004G038082F03LogK_exact q11EdgeS004G038082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F03LogArgument = N3.frac (2210158548112439715502657060728081648222361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (2210158548112439715502657060728081648222361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2210158548112439715502657060728081648222360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F03LogPositive.lo = N3.frac (913123609539) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G038082F03LogPositive.hi = N3.frac (1826247219079) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G038082F03LogValue.lo = N3.frac (913123609539) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G038082F03LogValue.hi = N3.frac (1826247219079) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (913123609539 : Int) * 274877906944 = (913123609539 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G038082F03LogPositive.lo = q11EdgeS004G038082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1826247219079 : Int) * 549755813888 = (1826247219079 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G038082F03LogPositive.hi = q11EdgeS004G038082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082F03AtanMagnitude : Rat := ((1457304211112308230981 : Rat) / 293977863770000000000)
def q11EdgeS004G038082F03AtanReduced : Rat := ((293977863770000000000 : Rat) / 1457304211112308230981)
def q11EdgeS004G038082F03AtanRatio : Rat := ((-281392756032308230981 : Rat) / 6123194708219232923924)
def q11EdgeS004G038082F03AtanDown : Rat := ((-25264149025 : Rat) / 549755813888)
def q11EdgeS004G038082F03AtanUp : Rat := ((-50528298049 : Rat) / 1099511627776)
def q11EdgeS004G038082F03AtanIndex : Nat := 1
theorem q11EdgeS004G038082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082F03AtanArgument = q11EdgeS004G038082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082F03AtanArgument = N3.frac (1457304211112308230981) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (1457304211112308230981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1457304211112308230981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082F03AtanMagnitude = N3.frac (1457304211112308230981) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1457304211112308230981 : Int) * 293977863770000000000 = (1457304211112308230981 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082F03AtanArgument = q11EdgeS004G038082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082F03AtanMagnitude = q11EdgeS004G038082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G038082F03AtanMagnitude = N3.frac (1457304211112308230981) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (1 : Int) * 293977863770000000000 < (1457304211112308230981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163326347342308230980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293977863770000000000 * (1457304211112308230981 : Int) = (293977863770000000000 : Int) * 1 * (1457304211112308230981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082F03AtanMagnitude) = N3.frac (293977863770000000000) (1457304211112308230981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082F03AtanReduced = N3.frac (293977863770000000000) (1457304211112308230981) := rfl
  have hInt14 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293977863770000000000 : Int) * 1457304211112308230981 = (293977863770000000000 : Int) * 1457304211112308230981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082F03AtanMagnitude) = q11EdgeS004G038082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082F03AtanIndex_exact : atIdx q11EdgeS004G038082F03AtanReduced = q11EdgeS004G038082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G038082F03AtanReduced = N3.frac (293977863770000000000) (1457304211112308230981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1457304211112308230981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457304211112308230980 rfl
  have hInt12 : (1 : Int) * 1457304211112308230981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 894518699047691769019 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1457304211112308230981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457304211112308230980 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (293977863770000000000 : Int) * 8 < (3 : Int) * 1457304211112308230981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2020089723176924692942 rfl
  have hBridge25 : q11EdgeS004G038082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G038082F03AtanIndex]
theorem q11EdgeS004G038082F03AtanRatio_exact : (q11EdgeS004G038082F03AtanReduced - (q11EdgeS004G038082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082F03AtanReduced * ((q11EdgeS004G038082F03AtanIndex : Rat) / 4)) = q11EdgeS004G038082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G038082F03AtanReduced = N3.frac (293977863770000000000) (1457304211112308230981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G038082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G038082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5829216844449232923924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293977863770000000000 : Int) * 4 - (1 : Int) * 1457304211112308230981) * (5829216844449232923924 : Int) = (-281392756032308230981 : Int) * 1457304211112308230981 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082F03AtanReduced - ((q11EdgeS004G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-281392756032308230981) (5829216844449232923924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293977863770000000000 : Int) * (1 : Int) * (1457304211112308230981 : Int) = (73494465942500000000 : Int) * 1457304211112308230981 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082F03AtanReduced * ((q11EdgeS004G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (73494465942500000000) (1457304211112308230981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1457304211112308230981 + (73494465942500000000 : Int) * 1) * (1457304211112308230981 : Int) = (1530798677054808230981 : Int) * 1 * 1457304211112308230981 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082F03AtanReduced * ((q11EdgeS004G038082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1530798677054808230981) (1457304211112308230981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5829216844449232923924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1457304211112308230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6123194708219232923924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1530798677054808230981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-281392756032308230981 : Int) * 1457304211112308230981 * (6123194708219232923924 : Int) = (-281392756032308230981 : Int) * 5829216844449232923924 * (1530798677054808230981 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082F03AtanReduced - ((q11EdgeS004G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F03AtanReduced * ((q11EdgeS004G038082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-281392756032308230981) (6123194708219232923924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082F03AtanRatio = N3.frac (-281392756032308230981) (6123194708219232923924) := rfl
  have hInt35 : (6123194708219232923924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6123194708219232923924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-281392756032308230981 : Int) * 6123194708219232923924 = (-281392756032308230981 : Int) * 6123194708219232923924 := rfl
  have hBridge38 : ((q11EdgeS004G038082F03AtanReduced - ((q11EdgeS004G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F03AtanReduced * ((q11EdgeS004G038082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082F03AtanDown_exact : rdn q11EdgeS004G038082F03AtanRatio = q11EdgeS004G038082F03AtanDown := by
  have hBridge1 : q11EdgeS004G038082F03AtanRatio = N3.frac (-281392756032308230981) (6123194708219232923924) := rfl
  have hInt2 : 0 < (6123194708219232923924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-50528298050 : Int) * 6123194708219232923924 ≤ (-281392756032308230981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5626119629922544219944 rfl
  have hInt4 : (-281392756032308230981 : Int) * 1099511627776 < ((-50528298050 : Int)+1) * 6123194708219232923924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497075078296688703979 rfl
  have hBridge5 : (rdn q11EdgeS004G038082F03AtanRatio) = N3.frac (-50528298050) 1099511627776 := root129_rdn_cert (-50528298050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-50528298050 : Int) * 549755813888 = (-25264149025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082F03AtanRatio) = q11EdgeS004G038082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082F03AtanUp_exact : rup q11EdgeS004G038082F03AtanRatio = q11EdgeS004G038082F03AtanUp := by
  have hBridge1 : q11EdgeS004G038082F03AtanRatio = N3.frac (-281392756032308230981) (6123194708219232923924) := rfl
  have hInt2 : 0 < (6123194708219232923924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-50528298049 : Int)-1) * 6123194708219232923924 < (-281392756032308230981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5626119629922544219943 rfl
  have hInt4 : (-281392756032308230981 : Int) * 1099511627776 ≤ (-50528298049 : Int) * 6123194708219232923924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 497075078296688703980 rfl
  have hBridge5 : (rup q11EdgeS004G038082F03AtanRatio) = N3.frac (-50528298049) 1099511627776 := root129_rup_cert (-50528298049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F03AtanUp = N3.frac (-50528298049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-50528298049 : Int) * 1099511627776 = (-50528298049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082F03AtanRatio) = q11EdgeS004G038082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082F03AtanH0 : Rat := ((1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G038082F03AtanH1 : Rat := ((1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G038082F03AtanH2 : Rat := ((19102828359006240052171489551633455658920237956299035826884094070226901637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G038082F03AtanH3 : Rat := ((9028213173040704583525792768682940082121307439039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G038082F03AtanH4 : Rat := ((3318801508906613554386359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G038082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F03AtanP1 : Rat := ((638277225957408450625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G038082F03AtanP2 : Rat := ((407397817175884644029579972578163062890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G038082F03AtanP3 : Rat := ((260032748608127100441683852966855833594917688266342715087890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G038082F03AtanP4 : Rat := ((165972981439675529073881336515939049277103589289909256882750380416068798980712890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G038082F03AtanP5 : Rat := ((105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G038082F03AtanP6 : Rat := ((67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G038082F03AtanH6_exact : hsum (-q11EdgeS004G038082F03AtanDown ^ 2) 6 0 = q11EdgeS004G038082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge8 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (-638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082F03AtanH5_exact : hsum (-q11EdgeS004G038082F03AtanDown ^ 2) 5 1 = q11EdgeS004G038082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge8 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (-638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-638277225957408450625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH6)) = q11EdgeS004G038082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F03AtanDown ^ 2) 5 0 q11EdgeS004G038082F03AtanH6 q11EdgeS004G038082F03AtanH5 q11EdgeS004G038082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_56baaef7487af138 : q11EdgeS004G038082F03AtanH4 = N3.frac (3318801508906613554386359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanH4_exact : hsum (-q11EdgeS004G038082F03AtanDown ^ 2) 4 2 = q11EdgeS004G038082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge8 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (-638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F03AtanH4 = N3.frac (3318801508906613554386359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_56baaef7487af138
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-638277225957408450625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-638277225957408450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH5) = N3.frac (-638277225957408450625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-638277225957408450625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318801508906613554386359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH5)) = N3.frac (3318801508906613554386359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318801508906613554386359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318801508906613554386359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH5)) = q11EdgeS004G038082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F03AtanDown ^ 2) 4 1 q11EdgeS004G038082F03AtanH5 q11EdgeS004G038082F03AtanH4 q11EdgeS004G038082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6226de520c18720e : q11EdgeS004G038082F03AtanH3 = N3.frac (9028213173040704583525792768682940082121307439039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanH3_exact : hsum (-q11EdgeS004G038082F03AtanDown ^ 2) 3 3 = q11EdgeS004G038082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge8 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (-638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F03AtanH3 = N3.frac (9028213173040704583525792768682940082121307439039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6226de520c18720e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F03AtanH4 = N3.frac (3318801508906613554386359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_56baaef7487af138
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-638277225957408450625 : Int) * (3318801508906613554386359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2118315420608174694215304821294443142825024375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH4) = N3.frac (-2118315420608174694215304821294443142825024375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2118315420608174694215304821294443142825024375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028213173040704583525792768682940082121307439039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH4)) = N3.frac (9028213173040704583525792768682940082121307439039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028213173040704583525792768682940082121307439039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028213173040704583525792768682940082121307439039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH4)) = q11EdgeS004G038082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F03AtanDown ^ 2) 3 2 q11EdgeS004G038082F03AtanH4 q11EdgeS004G038082F03AtanH3 q11EdgeS004G038082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3977862255b2eb94 : q11EdgeS004G038082F03AtanH2 = N3.frac (19102828359006240052171489551633455658920237956299035826884094070226901637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanH2_exact : hsum (-q11EdgeS004G038082F03AtanDown ^ 2) 2 4 = q11EdgeS004G038082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge8 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (-638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F03AtanH2 = N3.frac (19102828359006240052171489551633455658920237956299035826884094070226901637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3977862255b2eb94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F03AtanH3 = N3.frac (9028213173040704583525792768682940082121307439039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6226de520c18720e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-638277225957408450625 : Int) * (9028213173040704583525792768682940082121307439039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5762502859440553319530739719691779054847222911455140805284615628949375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH3) = N3.frac (-5762502859440553319530739719691779054847222911455140805284615628949375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5762502859440553319530739719691779054847222911455140805284615628949375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19102828359006240052171489551633455658920237956299035826884094070226901637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH3)) = N3.frac (19102828359006240052171489551633455658920237956299035826884094070226901637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19102828359006240052171489551633455658920237956299035826884094070226901637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19102828359006240052171489551633455658920237956299035826884094070226901637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH3)) = q11EdgeS004G038082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F03AtanDown ^ 2) 2 3 q11EdgeS004G038082F03AtanH3 q11EdgeS004G038082F03AtanH2 q11EdgeS004G038082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb6ee2bd7cc36ea9 : q11EdgeS004G038082F03AtanH1 = N3.frac (1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanH1_exact : hsum (-q11EdgeS004G038082F03AtanDown ^ 2) 1 5 = q11EdgeS004G038082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge8 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (-638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F03AtanH1 = N3.frac (1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb6ee2bd7cc36ea9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F03AtanH2 = N3.frac (19102828359006240052171489551633455658920237956299035826884094070226901637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3977862255b2eb94
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-638277225957408450625 : Int) * (19102828359006240052171489551633455658920237956299035826884094070226901637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2438580058585403191987069825637884254712783739881536667991147261996369624489001032694889234625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH2) = N3.frac (-2438580058585403191987069825637884254712783739881536667991147261996369624489001032694889234625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2438580058585403191987069825637884254712783739881536667991147261996369624489001032694889234625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH2)) = N3.frac (1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH2)) = q11EdgeS004G038082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F03AtanDown ^ 2) 1 4 q11EdgeS004G038082F03AtanH2 q11EdgeS004G038082F03AtanH1 q11EdgeS004G038082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb0fde5533c80d99 : q11EdgeS004G038082F03AtanH0 = N3.frac (1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanH0_exact : hsum (-q11EdgeS004G038082F03AtanDown ^ 2) 0 6 = q11EdgeS004G038082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge8 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (-638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F03AtanH0 = N3.frac (1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb0fde5533c80d99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F03AtanH1 = N3.frac (1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb6ee2bd7cc36ea9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-638277225957408450625 : Int) * (1924955971885673303969145797850793906656321375105379361213909678546334711060385870277087306399551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1228655557825334688278411403060640239912563885108465143349597601345858037832538018698650353888058550983823770105669375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH1) = N3.frac (-1228655557825334688278411403060640239912563885108465143349597601345858037832538018698650353888058550983823770105669375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1228655557825334688278411403060640239912563885108465143349597601345858037832538018698650353888058550983823770105669375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH1)) = N3.frac (1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F03AtanDown ^ 2)) * q11EdgeS004G038082F03AtanH1)) = q11EdgeS004G038082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F03AtanDown ^ 2) 0 5 q11EdgeS004G038082F03AtanH1 q11EdgeS004G038082F03AtanH0 q11EdgeS004G038082F03AtanH1_exact hBridge33
theorem q11EdgeS004G038082F03AtanP0_exact : (q11EdgeS004G038082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea372e9dc862db8b : q11EdgeS004G038082F03AtanP1 = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanP1_exact : (q11EdgeS004G038082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G038082F03AtanP1 = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea372e9dc862db8b
  have hBridge2 : q11EdgeS004G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge10 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (638277225957408450625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F03AtanP0 * (q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (638277225957408450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (638277225957408450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F03AtanP0 * (q11EdgeS004G038082F03AtanDown ^ 2)) = q11EdgeS004G038082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03AtanDown ^ 2) 0 q11EdgeS004G038082F03AtanP0 q11EdgeS004G038082F03AtanP1 q11EdgeS004G038082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_adcf653a5442a49c : q11EdgeS004G038082F03AtanP2 = N3.frac (407397817175884644029579972578163062890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanP2_exact : (q11EdgeS004G038082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G038082F03AtanP2 = N3.frac (407397817175884644029579972578163062890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_adcf653a5442a49c
  have hBridge2 : q11EdgeS004G038082F03AtanP1 = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea372e9dc862db8b
  have hBridge3 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge10 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (638277225957408450625 : Int) * (638277225957408450625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (407397817175884644029579972578163062890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F03AtanP1 * (q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (407397817175884644029579972578163062890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407397817175884644029579972578163062890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (407397817175884644029579972578163062890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F03AtanP1 * (q11EdgeS004G038082F03AtanDown ^ 2)) = q11EdgeS004G038082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03AtanDown ^ 2) 1 q11EdgeS004G038082F03AtanP1 q11EdgeS004G038082F03AtanP2 q11EdgeS004G038082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b237dc0935a79798 : q11EdgeS004G038082F03AtanP3 = N3.frac (260032748608127100441683852966855833594917688266342715087890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanP3_exact : (q11EdgeS004G038082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G038082F03AtanP3 = N3.frac (260032748608127100441683852966855833594917688266342715087890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b237dc0935a79798
  have hBridge2 : q11EdgeS004G038082F03AtanP2 = N3.frac (407397817175884644029579972578163062890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_adcf653a5442a49c
  have hBridge3 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge10 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407397817175884644029579972578163062890625 : Int) * (638277225957408450625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (260032748608127100441683852966855833594917688266342715087890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F03AtanP2 * (q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (260032748608127100441683852966855833594917688266342715087890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260032748608127100441683852966855833594917688266342715087890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (260032748608127100441683852966855833594917688266342715087890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F03AtanP2 * (q11EdgeS004G038082F03AtanDown ^ 2)) = q11EdgeS004G038082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03AtanDown ^ 2) 2 q11EdgeS004G038082F03AtanP2 q11EdgeS004G038082F03AtanP3 q11EdgeS004G038082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9bc2c501bc963cd3 : q11EdgeS004G038082F03AtanP4 = N3.frac (165972981439675529073881336515939049277103589289909256882750380416068798980712890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanP4_exact : (q11EdgeS004G038082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G038082F03AtanP4 = N3.frac (165972981439675529073881336515939049277103589289909256882750380416068798980712890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bc2c501bc963cd3
  have hBridge2 : q11EdgeS004G038082F03AtanP3 = N3.frac (260032748608127100441683852966855833594917688266342715087890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b237dc0935a79798
  have hBridge3 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge10 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260032748608127100441683852966855833594917688266342715087890625 : Int) * (638277225957408450625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (165972981439675529073881336515939049277103589289909256882750380416068798980712890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F03AtanP3 * (q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (165972981439675529073881336515939049277103589289909256882750380416068798980712890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165972981439675529073881336515939049277103589289909256882750380416068798980712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (165972981439675529073881336515939049277103589289909256882750380416068798980712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F03AtanP3 * (q11EdgeS004G038082F03AtanDown ^ 2)) = q11EdgeS004G038082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03AtanDown ^ 2) 3 q11EdgeS004G038082F03AtanP3 q11EdgeS004G038082F03AtanP4 q11EdgeS004G038082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_61c78959e6ebbef2 : q11EdgeS004G038082F03AtanP5 = N3.frac (105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanP5_exact : (q11EdgeS004G038082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G038082F03AtanP5 = N3.frac (105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_61c78959e6ebbef2
  have hBridge2 : q11EdgeS004G038082F03AtanP4 = N3.frac (165972981439675529073881336515939049277103589289909256882750380416068798980712890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bc2c501bc963cd3
  have hBridge3 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge10 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165972981439675529073881336515939049277103589289909256882750380416068798980712890625 : Int) * (638277225957408450625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F03AtanP4 * (q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F03AtanP4 * (q11EdgeS004G038082F03AtanDown ^ 2)) = q11EdgeS004G038082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03AtanDown ^ 2) 4 q11EdgeS004G038082F03AtanP4 q11EdgeS004G038082F03AtanP5 q11EdgeS004G038082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_385c215de9413d1f : q11EdgeS004G038082F03AtanP6 = N3.frac (67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanP6_exact : (q11EdgeS004G038082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G038082F03AtanP6 = N3.frac (67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_385c215de9413d1f
  have hBridge2 : q11EdgeS004G038082F03AtanP5 = N3.frac (105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_61c78959e6ebbef2
  have hBridge3 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25264149025 : Int) * (-25264149025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638277225957408450625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F03AtanDown ^ 2) = (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanDown) := pow_two q11EdgeS004G038082F03AtanDown
  have hBridge10 : (q11EdgeS004G038082F03AtanDown ^ 2) = N3.frac (638277225957408450625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105936774177196536603455429644036616190557375794830274694612428758621897425270024035382423496246337890625 : Int) * (638277225957408450625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F03AtanP5 * (q11EdgeS004G038082F03AtanDown ^ 2)) = N3.frac (67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F03AtanP5 * (q11EdgeS004G038082F03AtanDown ^ 2)) = q11EdgeS004G038082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F03AtanDown ^ 2) 5 q11EdgeS004G038082F03AtanP5 q11EdgeS004G038082F03AtanP6 q11EdgeS004G038082F03AtanP5_exact hBridge19
def q11EdgeS004G038082F03AtanSeries : QI := ⟨((-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725 : Rat) / (9009 * 2 ^ 507)), ((-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G038082F03AtanShifted : QI := ⟨((358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G038082F03AtanPositive : QI := ⟨((2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G038082F03AtanValue : QI := ⟨((1508244710629 : Rat) / 1099511627776), ((1508244710631 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6b50b6e551d54136 : q11EdgeS004G038082F03AtanSeries.lo = N3.frac (-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58b3793703d35659 : q11EdgeS004G038082F03AtanSeries.hi = N3.frac (-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanSeries_exact : atser q11EdgeS004G038082F03AtanRatio = q11EdgeS004G038082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082F03AtanRatio q11EdgeS004G038082F03AtanDown q11EdgeS004G038082F03AtanUp q11EdgeS004G038082F03AtanH0 q11EdgeS004G038082F03AtanP6 q11EdgeS004G038082F03AtanSeries
    q11EdgeS004G038082F03AtanDown_exact q11EdgeS004G038082F03AtanUp_exact q11EdgeS004G038082F03AtanH0_exact q11EdgeS004G038082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F03AtanDown = N3.frac (-25264149025) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082F03AtanUp = N3.frac (-50528298049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082F03AtanH0 = N3.frac (1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb0fde5533c80d99
  have hBridge7 : q11EdgeS004G038082F03AtanP6 = N3.frac (67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_385c215de9413d1f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-25264149025 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25264149024 rfl
  have hBridge11 : q11EdgeS004G038082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-25264149025 : Int) * (1746329123264662607334721575118508919242984032238575025473493111463760393971611747018746886582767719950071740855982233857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-44119519216856030628049463930676741371546438776170763797205501155331378480191510796122220811381816673778078020426716218915648539425 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanH0) = N3.frac (-44119519216856030628049463930676741371546438776170763797205501155331378480191510796122220811381816673778078020426716218915648539425) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G038082F03AtanDown) = N3.frac (25264149025) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25264149025) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25264149025 : Int) * (67617030348697426492064702360008792097239825003375763992959274658775409965496378741112645516930906724139280378818511962890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1708286731357439497529505620365531323854909230050206429591352165735207981373770620613311770651740588107029344346729339659214019775390625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G038082F03AtanDown) * q11EdgeS004G038082F03AtanP6) = N3.frac (1708286731357439497529505620365531323854909230050206429591352165735207981373770620613311770651740588107029344346729339659214019775390625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1708286731357439497529505620365531323854909230050206429591352165735207981373770620613311770651740588107029344346729339659214019775390625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1708286731357439497529505620365531323854909230050206429591352165735207981373770620613311770651740588107029344346729339659214019775390625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G038082F03AtanDown) * q11EdgeS004G038082F03AtanP6) / (13 : Rat)) = N3.frac (1708286731357439497529505620365531323854909230050206429591352165735207981373770620613311770651740588107029344346729339659214019775390625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-44119519216856030628049463930676741371546438776170763797205501155331378480191510796122220811381816673778078020426716218915648539425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1708286731357439497529505620365531323854909230050206429591352165735207981373770620613311770651740588107029344346729339659214019775390625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanH0) - (((-q11EdgeS004G038082F03AtanDown) * q11EdgeS004G038082F03AtanP6) / (13 : Rat))) = N3.frac (-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-44119519216856030628049463930676741371546438776170763797205501155331378480191510796122220811381816673778078020426716218915648539425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1708286731357439497529505620365531323854909230050206429591352165735207981373770620613311770651740588107029344346729339659214019775390625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-173345984273283440945735445871771148747164796332710565235478489861315580796769045125304931127293744210153522872083682308115602559929765054636165721417010475 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanH0) + (((-q11EdgeS004G038082F03AtanDown) * q11EdgeS004G038082F03AtanP6) / (13 : Rat))) = N3.frac (-173345984273283440945735445871771148747164796332710565235478489861315580796769045125304931127293744210153522872083682308115602559929765054636165721417010475) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-50528298049 : Int) * 549755813888 - (-25264149025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G038082F03AtanUp - q11EdgeS004G038082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-173345984273283440945735445871771148747164796332710565235478489861315580796769045125304931127293744210153522872083682308115602559929765054636165721417010475 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanH0) + (((-q11EdgeS004G038082F03AtanDown) * q11EdgeS004G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F03AtanUp - q11EdgeS004G038082F03AtanDown)) = N3.frac (-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G038082F03AtanSeries.lo = N3.frac (-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b50b6e551d54136
  have hBridge53 : q11EdgeS004G038082F03AtanSeries.hi = N3.frac (-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58b3793703d35659
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanH0) - (((-q11EdgeS004G038082F03AtanDown) * q11EdgeS004G038082F03AtanP6) / (13 : Rat))) = q11EdgeS004G038082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G038082F03AtanDown * q11EdgeS004G038082F03AtanH0) + (((-q11EdgeS004G038082F03AtanDown) * q11EdgeS004G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F03AtanUp - q11EdgeS004G038082F03AtanDown)) = q11EdgeS004G038082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6b7d567419faadd7 : q11EdgeS004G038082F03AtanShifted.lo = N3.frac (358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e5cef9aba4157aa : q11EdgeS004G038082F03AtanShifted.hi = N3.frac (358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanShifted_exact : atanS q11EdgeS004G038082F03AtanReduced = q11EdgeS004G038082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082F03AtanReduced q11EdgeS004G038082F03AtanRatio q11EdgeS004G038082F03AtanIndex q11EdgeS004G038082F03AtanSeries q11EdgeS004G038082F03AtanShifted
    q11EdgeS004G038082F03AtanIndex_exact q11EdgeS004G038082F03AtanRatio_exact q11EdgeS004G038082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082F03AtanSeries.lo = N3.frac (-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b50b6e551d54136
  have hBridge9 : q11EdgeS004G038082F03AtanSeries.hi = N3.frac (-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58b3793703d35659
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-173345984273283443313420855533182292323059586159336980098382682710901692210383146834303193311339824380203636995396137424458273824496629822306797130108416725 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G038082F03AtanSeries.lo) = N3.frac (358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-173345984269850355900594238106571342906929611365853983122774788067115123637434941854427579018936342149301594262686846270216096668124944398765229666445774123 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G038082F03AtanSeries.hi) = N3.frac (358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082F03AtanShifted.lo = N3.frac (358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b7d567419faadd7
  have hBridge21 : q11EdgeS004G038082F03AtanShifted.hi = N3.frac (358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e5cef9aba4157aa
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G038082F03AtanSeries.lo) = q11EdgeS004G038082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G038082F03AtanSeries.hi) = q11EdgeS004G038082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c9a82a84a9ed6175 : q11EdgeS004G038082F03AtanPositive.lo = N3.frac (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5213dbc431501f9d : q11EdgeS004G038082F03AtanPositive.hi = N3.frac (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F03AtanPositive_exact : atanP q11EdgeS004G038082F03AtanMagnitude = q11EdgeS004G038082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082F03AtanMagnitude q11EdgeS004G038082F03AtanReduced q11EdgeS004G038082F03AtanShifted q11EdgeS004G038082F03AtanPositive
    q11EdgeS004G038082F03AtanReduced_exact q11EdgeS004G038082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F03AtanMagnitude = N3.frac (1457304211112308230981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (1 : Int) * 293977863770000000000 < (1457304211112308230981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163326347342308230980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082F03AtanShifted.lo = N3.frac (358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b7d567419faadd7
  have hBridge24 : q11EdgeS004G038082F03AtanShifted.hi = N3.frac (358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e5cef9aba4157aa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (358285485273241824032045786486134538620496247804196682568946175236773051736511635788249558947985285661534820298922956154450825679846637475036429775731245935919428463193049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F03AtanShifted.hi) = N3.frac (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (358285485271604800382650773020651706190844570556178762928041870226385691607540212736758203027390703687730561914351454796658974769887886881111712225785679630978029939627047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F03AtanShifted.lo) = N3.frac (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082F03AtanPositive.lo = N3.frac (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9a82a84a9ed6175
  have hBridge46 : q11EdgeS004G038082F03AtanPositive.hi = N3.frac (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5213dbc431501f9d
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F03AtanShifted.hi) = q11EdgeS004G038082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F03AtanShifted.lo) = q11EdgeS004G038082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082F03AtanValue_exact : atanI q11EdgeS004G038082F03AtanArgument = q11EdgeS004G038082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082F03AtanArgument q11EdgeS004G038082F03AtanMagnitude q11EdgeS004G038082F03AtanPositive q11EdgeS004G038082F03AtanValue
    q11EdgeS004G038082F03AtanMagnitude_exact q11EdgeS004G038082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F03AtanArgument = N3.frac (1457304211112308230981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (1457304211112308230981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1457304211112308230981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F03AtanPositive.lo = N3.frac (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9a82a84a9ed6175
  have hBridge10 : q11EdgeS004G038082F03AtanPositive.hi = N3.frac (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5213dbc431501f9d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1508244710629 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204088569117093469917664717563341817896941736671338896380384174586168308898757232275284027576342694343148073940423027063647501662687439820164387688592551962030907857043456 rfl
  have hInt13 : (2469030552136486805115045110470090858953897406240227946079464753312130409467675577664949409277098619549241159437143095409297857847952690577588542389627023612845820527547431 : Int) * 1099511627776 < ((1508244710629 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1595836723029900066883411086801882838006361986033859509897385108566790026782987949911201584103593252420300298697833117938918310362573882568595176828783448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G038082F03AtanPositive.lo) = N3.frac (1508244710629) 1099511627776 := root129_rdn_cert (1508244710629 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1508244710631 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 204089824319413045385722855270984909478288347054849103758179964451656037757811229011839583451736243635454417194553052149870532187828205555400570368667942237953751030693887 rfl
  have hInt17 : (2469030552138123828773439750396308659067554462510071988999885576936043761628035847132205556876101927433977845880114276500906950621102721896526088999698896529731016873700313 : Int) * 1099511627776 ≤ (1508244710631 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1595835467827580491415352949094239746425015375650349302519589318701302297923933953174646028228199703127993955443703092852695279837433116833358994148708057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G038082F03AtanPositive.hi) = N3.frac (1508244710631) 1099511627776 := root129_rup_cert (1508244710631 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082F03AtanValue.lo = N3.frac (1508244710629) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082F03AtanValue.hi = N3.frac (1508244710631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1508244710629 : Int) * 1099511627776 = (1508244710629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082F03AtanPositive.lo) = q11EdgeS004G038082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1508244710631 : Int) * 1099511627776 = (1508244710631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082F03AtanPositive.hi) = q11EdgeS004G038082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082F03 : EV := ⟨⟨((2660170499255 : Rat) / 549755813888), ((2660170499259 : Rat) / 549755813888)⟩, ⟨((913123609539 : Rat) / 549755813888), ((1826247219079 : Rat) / 1099511627776)⟩, ⟨((1508244710629 : Rat) / 1099511627776), ((1508244710631 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082F03AtU_exact : edge q11EdgeS004G038082F03U q11EdgeS004G038082Y = q11EdgeS004G038082F03 := by
  refine q11Edge082_exact q11EdgeS004G038082F03U q11EdgeS004G038082Y q11EdgeS004G038082F03LogArgument q11EdgeS004G038082F03AtanArgument q11EdgeS004G038082F03LogValue q11EdgeS004G038082F03AtanValue q11EdgeS004G038082F03
    q11EdgeS004G038082F03LogArgument_exact q11EdgeS004G038082F03AtanArgument_exact q11EdgeS004G038082F03LogValue_exact q11EdgeS004G038082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F03U = N3.frac (1457304211112308230981) (282400206314498845000) := rfl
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
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (1457304211112308230981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1457304211112308230981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082F03LogValue.lo = N3.frac (913123609539) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G038082F03LogValue.hi = N3.frac (1826247219079) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (913123609539 : Int) * (549755813888 : Int) = (913123609539 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.lo) = N3.frac (913123609539) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1826247219079 : Int) * (1099511627776 : Int) = (1826247219079 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.hi) = N3.frac (1826247219079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082F03AtanValue.lo = N3.frac (1508244710629) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082F03AtanValue.hi = N3.frac (1508244710631) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((913123609539 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (363367795651 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.lo) - (1 : Rat)) = N3.frac (363367795651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1457304211112308230981 : Int) * (363367795651 : Int) * (155251155264566429427810959360000 : Int) = (529537418784798980686029315263631 : Int) * 282400206314498845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.lo) - (1 : Rat))) = N3.frac (529537418784798980686029315263631) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (1508244710629 : Int) * (485159860201770091961909248 : Int) = (692797746989242551580203125 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082F03AtanValue.lo) = N3.frac (692797746989242551580203125) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((529537418784798980686029315263631 : Int) * 485159860201770091961909248 + (692797746989242551580203125 : Int) * 155251155264566429427810959360000) * (155251155264566429427810959360000 : Int) = (751232697821356597191694315263631 : Int) * 155251155264566429427810959360000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F03AtanValue.lo)) = N3.frac (751232697821356597191694315263631) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1826247219079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (726735591303 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.hi) - (1 : Rat)) = N3.frac (726735591303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1457304211112308230981 : Int) * (726735591303 : Int) * (310502310529132858855621918720000 : Int) = (1059074837571055265583170938758243 : Int) * 282400206314498845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.hi) - (1 : Rat))) = N3.frac (1059074837571055265583170938758243) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (1508244710631 : Int) * (485159860201770091961909248 : Int) = (692797746990161232404484375 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082F03AtanValue.hi) = N3.frac (692797746990161232404484375) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1059074837571055265583170938758243 : Int) * 485159860201770091961909248 + (692797746990161232404484375 : Int) * 310502310529132858855621918720000) * (310502310529132858855621918720000 : Int) = (1502465395644758454322040938758243 : Int) * 310502310529132858855621918720000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F03AtanValue.hi)) = N3.frac (1502465395644758454322040938758243) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (155251155264566429427810959360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5320340998510 : Int) * 155251155264566429427810959360000 ≤ (751232697821356597191694315263631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1320670610959398017212828614656 rfl
  have hInt80 : (751232697821356597191694315263631 : Int) * 1099511627776 < ((5320340998510 : Int)+1) * 155251155264566429427810959360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153930484653607031410598130745343 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F03AtanValue.lo))) = N3.frac (5320340998510) 1099511627776 := root129_rdn_cert (5320340998510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (310502310529132858855621918720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5320340998518 : Int)-1) * 310502310529132858855621918720000 < (1502465395644758454322040938758243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77912251890630106790674529517567 rfl
  have hInt84 : (1502465395644758454322040938758243 : Int) * 1099511627776 ≤ (5320340998518 : Int) * 310502310529132858855621918720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232590058638502752064947389202432 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F03AtanValue.hi))) = N3.frac (5320340998518) 1099511627776 := root129_rup_cert (5320340998518 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082F03.g.lo = N3.frac (2660170499255) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5320340998510 : Int) * 549755813888 = (2660170499255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F03AtanValue.lo))) = q11EdgeS004G038082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082F03.g.hi = N3.frac (2660170499259) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5320340998518 : Int) * 549755813888 = (2660170499259 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F03AtanValue.hi))) = q11EdgeS004G038082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082F03.l.lo = N3.frac (913123609539) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (913123609539 : Int) * 549755813888 = (913123609539 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.lo) = q11EdgeS004G038082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082F03.l.hi = N3.frac (1826247219079) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1826247219079 : Int) * 1099511627776 = (1826247219079 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F03LogValue.hi) = q11EdgeS004G038082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082F03.a.lo = N3.frac (1508244710629) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1508244710629 : Int) * 1099511627776 = (1508244710629 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082F03AtanValue.lo = q11EdgeS004G038082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082F03.a.hi = N3.frac (1508244710631) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1508244710631 : Int) * 1099511627776 = (1508244710631 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082F03AtanValue.hi = q11EdgeS004G038082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082F03_exact : edge (q11EdgeS004G038082X + frequencyEdge 3) q11EdgeS004G038082Y = q11EdgeS004G038082F03 := by
  rw [q11EdgeS004G038082F03U_exact]
  exact q11EdgeS004G038082F03AtU_exact

end Li2Lean.P0.Q11Data
end
