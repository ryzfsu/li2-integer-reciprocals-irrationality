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
def q11EdgeS004G038082F04U : Rat := ((1739704417426807075981 : Rat) / 282400206314498845000)
def q11EdgeS004G038082F04LogArgument : Rat := ((3112994444401118878377064896261451107112361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082F04AtanArgument : Rat := ((1739704417426807075981 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082F04U_exact : q11EdgeS004G038082X + frequencyEdge 4 = q11EdgeS004G038082F04U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 2 + (9 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (1739704417426807075981 : Int) * 282400206314498845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G038082X + frequencyEdge 4) = N3.frac (1739704417426807075981) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082F04U = N3.frac (1739704417426807075981) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1739704417426807075981 : Int) * 282400206314498845000 = (1739704417426807075981 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X + frequencyEdge 4) = q11EdgeS004G038082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082F04LogArgument_exact : q11EdgeS004G038082F04U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082F04LogArgument := by
  have hBridge1 : q11EdgeS004G038082F04U = N3.frac (1739704417426807075981) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1739704417426807075981 : Int) * (1739704417426807075981 : Int) * (79749876526471513328433663506334025000000 : Int) = (3026571460014346199764164896261451107112361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082F04U * q11EdgeS004G038082F04U) = N3.frac (3026571460014346199764164896261451107112361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04U ^ 2) = (q11EdgeS004G038082F04U * q11EdgeS004G038082F04U) := pow_two q11EdgeS004G038082F04U
  have hBridge8 : (q11EdgeS004G038082F04U ^ 2) = N3.frac (3026571460014346199764164896261451107112361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3026571460014346199764164896261451107112361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (3112994444401118878377064896261451107112361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082F04U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (3112994444401118878377064896261451107112361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082F04LogArgument = N3.frac (3112994444401118878377064896261451107112361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3112994444401118878377064896261451107112361 : Int) * 79749876526471513328433663506334025000000 = (3112994444401118878377064896261451107112361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082F04U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082F04AtanArgument_exact : q11EdgeS004G038082F04U / q11EdgeS004G038082Y = q11EdgeS004G038082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G038082F04U = N3.frac (1739704417426807075981) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1739704417426807075981 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (1739704417426807075981 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082F04U / q11EdgeS004G038082Y) = N3.frac (1739704417426807075981) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082F04AtanArgument = N3.frac (1739704417426807075981) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1739704417426807075981 : Int) * 293977863770000000000 = (1739704417426807075981 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082F04U / q11EdgeS004G038082Y) = q11EdgeS004G038082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082F04LogK : Int := 5
def q11EdgeS004G038082F04LogDown : Rat := ((1341214297869 : Rat) / 1099511627776)
def q11EdgeS004G038082F04LogUp : Rat := ((670607148935 : Rat) / 549755813888)
def q11EdgeS004G038082F04LogY : Rat := ((241702670093 : Rat) / 2440725925645)
theorem q11EdgeS004G038082F04LogK_exact : logRed q11EdgeS004G038082F04LogArgument = q11EdgeS004G038082F04LogK := by
  have hBridge1 : q11EdgeS004G038082F04LogArgument = N3.frac (3112994444401118878377064896261451107112361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (35360940744395395497566017034921212961241 : Int) * 3112994444401118878377064896261451107112361 + (-1380295705530798095301339969687314486970053 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082F04LogArgument.num = (3112994444401118878377064896261451107112361 : Int) ∧ q11EdgeS004G038082F04LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (35360940744395395497566017034921212961241) (-1380295705530798095301339969687314486970053) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3112994444401118878377064896261451107112361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3112994444401118878377064896261451107112361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3112994444401118878377064896261451107112361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 79749876526471513328433663506334025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (79749876526471513328433663506334025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 79749876526471513328433663506334025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5103992097694176853019754464405377600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3112994444401118878377064896261451107112361 : Int) * 1 * (5103992097694176853019754464405377600000000 : Int) = (3112994444401118878377064896261451107112361 : Int) * 79749876526471513328433663506334025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082F04LogArgument / pow2z (6 : Int)) = N3.frac (3112994444401118878377064896261451107112361) (5103992097694176853019754464405377600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5103992097694176853019754464405377600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5103992097694176853019754464405377599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3112994444401118878377064896261451107112361 : Int) * 3 ≤ (4 : Int) * 5103992097694176853019754464405377600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11076985057573350776947823168837157078662917 rfl
  have hBridge42 : (q11EdgeS004G038082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (5103992097694176853019754464405377600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5103992097694176853019754464405377599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (3112994444401118878377064896261451107112361 : Int) * 3 < (2 : Int) * 5103992097694176853019754464405377600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869000862184997070908314240026401878662916 rfl
  have hBridge46 : (q11EdgeS004G038082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 135 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G038082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3112994444401118878377064896261451107112361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G038082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G038082F04LogDown_exact : rdn (q11EdgeS004G038082F04LogArgument / pow2z q11EdgeS004G038082F04LogK) = q11EdgeS004G038082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogArgument = N3.frac (3112994444401118878377064896261451107112361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2551996048847088426509877232202688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3112994444401118878377064896261451107112361 : Int) * 1 * (2551996048847088426509877232202688800000000 : Int) = (3112994444401118878377064896261451107112361 : Int) * 79749876526471513328433663506334025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F04LogArgument / pow2z q11EdgeS004G038082F04LogK) = N3.frac (3112994444401118878377064896261451107112361) (2551996048847088426509877232202688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2551996048847088426509877232202688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1341214297869 : Int) * 2551996048847088426509877232202688800000000 ≤ (3112994444401118878377064896261451107112361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2209016533648995011498348475039206840539136 rfl
  have hInt18 : (3112994444401118878377064896261451107112361 : Int) * 1099511627776 < ((1341214297869 : Int)+1) * 2551996048847088426509877232202688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342979515198093415011528757163481959460863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082F04LogArgument / pow2z q11EdgeS004G038082F04LogK)) = N3.frac (1341214297869) 1099511627776 := root129_rdn_cert (1341214297869 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F04LogDown = N3.frac (1341214297869) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1341214297869 : Int) * 1099511627776 = (1341214297869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082F04LogArgument / pow2z q11EdgeS004G038082F04LogK)) = q11EdgeS004G038082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F04LogUp_exact : rup (q11EdgeS004G038082F04LogArgument / pow2z q11EdgeS004G038082F04LogK) = q11EdgeS004G038082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogArgument = N3.frac (3112994444401118878377064896261451107112361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2551996048847088426509877232202688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3112994444401118878377064896261451107112361 : Int) * 1 * (2551996048847088426509877232202688800000000 : Int) = (3112994444401118878377064896261451107112361 : Int) * 79749876526471513328433663506334025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F04LogArgument / pow2z q11EdgeS004G038082F04LogK) = N3.frac (3112994444401118878377064896261451107112361) (2551996048847088426509877232202688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2551996048847088426509877232202688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1341214297870 : Int)-1) * 2551996048847088426509877232202688800000000 < (3112994444401118878377064896261451107112361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2209016533648995011498348475039206840539135 rfl
  have hInt18 : (3112994444401118878377064896261451107112361 : Int) * 1099511627776 ≤ (1341214297870 : Int) * 2551996048847088426509877232202688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342979515198093415011528757163481959460864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082F04LogArgument / pow2z q11EdgeS004G038082F04LogK)) = N3.frac (1341214297870) 1099511627776 := root129_rup_cert (1341214297870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F04LogUp = N3.frac (670607148935) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1341214297870 : Int) * 549755813888 = (670607148935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082F04LogArgument / pow2z q11EdgeS004G038082F04LogK)) = q11EdgeS004G038082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F04LogY_exact : logCoordinate q11EdgeS004G038082F04LogDown = q11EdgeS004G038082F04LogY := by
  have hBridge1 : q11EdgeS004G038082F04LogDown = N3.frac (1341214297869) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1341214297869 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (241702670093 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082F04LogDown - (1 : Rat)) = N3.frac (241702670093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1341214297869 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2440725925645 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082F04LogDown + (1 : Rat)) = N3.frac (2440725925645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241702670093 : Int) * 1099511627776 * (2440725925645 : Int) = (241702670093 : Int) * 1099511627776 * (2440725925645 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082F04LogDown - (1 : Rat)) / (q11EdgeS004G038082F04LogDown + (1 : Rat))) = N3.frac (241702670093) (2440725925645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082F04LogDown = ((q11EdgeS004G038082F04LogDown - (1 : Rat)) / (q11EdgeS004G038082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082F04LogDown = N3.frac (241702670093) (2440725925645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt23 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241702670093 : Int) * 2440725925645 = (241702670093 : Int) * 2440725925645 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082F04LogDown = q11EdgeS004G038082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082F04LogH0 : Rat := ((745162650484579054886267084527467135974805065478587801394811158816180825278931595803372898808239483531447429473667436766680516 : Rat) / 742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875)
def q11EdgeS004G038082F04LogH1 : Rat := ((41805354114620338391034693259833504659618425685464965105325705477340473712774682036908911648431354209 : Rat) / 124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875)
def q11EdgeS004G038082F04LogH2 : Rat := ((4215353991293693307856707525436397996527407029636861792721433947059946614816 : Rat) / 20929038667449319378384196734496277907516777612621342041094013676503427796875)
def q11EdgeS004G038082F04LogH3 : Rat := ((505754303300426323699614104737626936946034981362409 : Rat) / 3513267771557482483964945010916750206471175940761875)
def q11EdgeS004G038082F04LogH4 : Rat := ((66054355111842833124984116 : Rat) / 589757161367448564797936475)
def q11EdgeS004G038082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F04LogP1 : Rat := ((58420180730085596628649 : Rat) / 5957143044115642068666025)
def q11EdgeS004G038082F04LogP2 : Rat := ((3412917516535864473931113878250376074807565201 : Rat) / 35487553248055378625908535463805557641122989300625)
def q11EdgeS004G038082F04LogP3 : Rat := ((199383258132900100327114634045863459776569486652398674132645852043449 : Rat) / 211404430984336559377618148833295736439563410228498404455495087641448765625)
def q11EdgeS004G038082F04LogP4 : Rat := ((11648005974677332754850398599364269303806352136637506597701676600917962441702963301866170401 : Rat) / 1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625)
def q11EdgeS004G038082F04LogP5 : Rat := ((680478614185766613014624859236814209555217781831461932020346438009408207596532672475215398960309286206510152418249 : Rat) / 7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625)
def q11EdgeS004G038082F04LogP6 : Rat := ((39753683623690674001156399618041091326130053212548820912675362091821294604501418860465873160926179153042711181515558037584563248983815601 : Rat) / 44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625)
theorem q11EdgeS004G038082F04LogH6_exact : hsum (q11EdgeS004G038082F04LogY ^ 2) 6 0 = q11EdgeS004G038082F04LogH6 := by
  have hBridge1 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt2 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge6 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge8 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082F04LogH5_exact : hsum (q11EdgeS004G038082F04LogY ^ 2) 5 1 = q11EdgeS004G038082F04LogH5 := by
  have hBridge1 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt2 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge6 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge8 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58420180730085596628649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5957143044115642068666025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH6)) = q11EdgeS004G038082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 5 0 q11EdgeS004G038082F04LogH6 q11EdgeS004G038082F04LogH5 q11EdgeS004G038082F04LogH6_exact hBridge32
theorem q11EdgeS004G038082F04LogH4_exact : hsum (q11EdgeS004G038082F04LogY ^ 2) 4 2 = q11EdgeS004G038082F04LogH4 := by
  have hBridge1 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt2 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge6 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge8 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogH4 = N3.frac (66054355111842833124984116) (589757161367448564797936475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65528573485272062755326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58420180730085596628649 : Int) * (1 : Int) * (65528573485272062755326275 : Int) = (58420180730085596628649 : Int) * 5957143044115642068666025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH5) = N3.frac (58420180730085596628649) (65528573485272062755326275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65528573485272062755326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589757161367448564797936475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65528573485272062755326275 + (58420180730085596628649 : Int) * 9) * (589757161367448564797936475 : Int) = (66054355111842833124984116 : Int) * 9 * 65528573485272062755326275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH5)) = N3.frac (66054355111842833124984116) (589757161367448564797936475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589757161367448564797936475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589757161367448564797936475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66054355111842833124984116 : Int) * 589757161367448564797936475 = (66054355111842833124984116 : Int) * 589757161367448564797936475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH5)) = q11EdgeS004G038082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 4 1 q11EdgeS004G038082F04LogH5 q11EdgeS004G038082F04LogH4 q11EdgeS004G038082F04LogH5_exact hBridge32
theorem q11EdgeS004G038082F04LogH3_exact : hsum (q11EdgeS004G038082F04LogY ^ 2) 3 3 = q11EdgeS004G038082F04LogH3 := by
  have hBridge1 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt2 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge6 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge8 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogH3 = N3.frac (505754303300426323699614104737626936946034981362409) (3513267771557482483964945010916750206471175940761875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F04LogH4 = N3.frac (66054355111842833124984116) (589757161367448564797936475) := rfl
  have hInt19 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (589757161367448564797936475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3513267771557482483964945010916750206471175940761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58420180730085596628649 : Int) * (66054355111842833124984116 : Int) * (3513267771557482483964945010916750206471175940761875 : Int) = (3858907363643111704621960320948336021581275539284 : Int) * 5957143044115642068666025 * 589757161367448564797936475 := rfl
  have hBridge23 : ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH4) = N3.frac (3858907363643111704621960320948336021581275539284) (3513267771557482483964945010916750206471175940761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3513267771557482483964945010916750206471175940761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3513267771557482483964945010916750206471175940761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3513267771557482483964945010916750206471175940761875 + (3858907363643111704621960320948336021581275539284 : Int) * 7) * (3513267771557482483964945010916750206471175940761875 : Int) = (505754303300426323699614104737626936946034981362409 : Int) * 7 * 3513267771557482483964945010916750206471175940761875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH4)) = N3.frac (505754303300426323699614104737626936946034981362409) (3513267771557482483964945010916750206471175940761875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3513267771557482483964945010916750206471175940761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3513267771557482483964945010916750206471175940761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (505754303300426323699614104737626936946034981362409 : Int) * 3513267771557482483964945010916750206471175940761875 = (505754303300426323699614104737626936946034981362409 : Int) * 3513267771557482483964945010916750206471175940761875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH4)) = q11EdgeS004G038082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 3 2 q11EdgeS004G038082F04LogH4 q11EdgeS004G038082F04LogH3 q11EdgeS004G038082F04LogH4_exact hBridge32
theorem q11EdgeS004G038082F04LogH2_exact : hsum (q11EdgeS004G038082F04LogY ^ 2) 2 4 = q11EdgeS004G038082F04LogH2 := by
  have hBridge1 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt2 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge6 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge8 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogH2 = N3.frac (4215353991293693307856707525436397996527407029636861792721433947059946614816) (20929038667449319378384196734496277907516777612621342041094013676503427796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F04LogH3 = N3.frac (505754303300426323699614104737626936946034981362409) (3513267771557482483964945010916750206471175940761875) := rfl
  have hInt19 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3513267771557482483964945010916750206471175940761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20929038667449319378384196734496277907516777612621342041094013676503427796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58420180730085596628649 : Int) * (505754303300426323699614104737626936946034981362409 : Int) * (20929038667449319378384196734496277907516777612621342041094013676503427796875 : Int) = (29546257803829432179868178537142415024051507112593384502631211759261055441 : Int) * 5957143044115642068666025 * 3513267771557482483964945010916750206471175940761875 := rfl
  have hBridge23 : ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH3) = N3.frac (29546257803829432179868178537142415024051507112593384502631211759261055441) (20929038667449319378384196734496277907516777612621342041094013676503427796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20929038667449319378384196734496277907516777612621342041094013676503427796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20929038667449319378384196734496277907516777612621342041094013676503427796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20929038667449319378384196734496277907516777612621342041094013676503427796875 + (29546257803829432179868178537142415024051507112593384502631211759261055441 : Int) * 5) * (20929038667449319378384196734496277907516777612621342041094013676503427796875 : Int) = (4215353991293693307856707525436397996527407029636861792721433947059946614816 : Int) * 5 * 20929038667449319378384196734496277907516777612621342041094013676503427796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH3)) = N3.frac (4215353991293693307856707525436397996527407029636861792721433947059946614816) (20929038667449319378384196734496277907516777612621342041094013676503427796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20929038667449319378384196734496277907516777612621342041094013676503427796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20929038667449319378384196734496277907516777612621342041094013676503427796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4215353991293693307856707525436397996527407029636861792721433947059946614816 : Int) * 20929038667449319378384196734496277907516777612621342041094013676503427796875 = (4215353991293693307856707525436397996527407029636861792721433947059946614816 : Int) * 20929038667449319378384196734496277907516777612621342041094013676503427796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH3)) = q11EdgeS004G038082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 2 3 q11EdgeS004G038082F04LogH3 q11EdgeS004G038082F04LogH2 q11EdgeS004G038082F04LogH3_exact hBridge32
theorem q11EdgeS004G038082F04LogH1_exact : hsum (q11EdgeS004G038082F04LogY ^ 2) 1 5 = q11EdgeS004G038082F04LogH1 := by
  have hBridge1 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt2 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge6 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge8 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogH1 = N3.frac (41805354114620338391034693259833504659618425685464965105325705477340473712774682036908911648431354209) (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F04LogH2 = N3.frac (4215353991293693307856707525436397996527407029636861792721433947059946614816) (20929038667449319378384196734496277907516777612621342041094013676503427796875) := rfl
  have hInt19 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20929038667449319378384196734496277907516777612621342041094013676503427796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58420180730085596628649 : Int) * (4215353991293693307856707525436397996527407029636861792721433947059946614816 : Int) * (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 : Int) = (246261742012665229644397228823913750105499614150634856251884668328192646374371688271410169793463584 : Int) * 5957143044115642068666025 * 20929038667449319378384196734496277907516777612621342041094013676503427796875 := rfl
  have hBridge23 : ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH2) = N3.frac (246261742012665229644397228823913750105499614150634856251884668328192646374371688271410169793463584) (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 + (246261742012665229644397228823913750105499614150634856251884668328192646374371688271410169793463584 : Int) * 3) * (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 : Int) = (41805354114620338391034693259833504659618425685464965105325705477340473712774682036908911648431354209 : Int) * 3 * 124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH2)) = N3.frac (41805354114620338391034693259833504659618425685464965105325705477340473712774682036908911648431354209) (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41805354114620338391034693259833504659618425685464965105325705477340473712774682036908911648431354209 : Int) * 124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 = (41805354114620338391034693259833504659618425685464965105325705477340473712774682036908911648431354209 : Int) * 124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH2)) = q11EdgeS004G038082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 1 4 q11EdgeS004G038082F04LogH2 q11EdgeS004G038082F04LogH1 q11EdgeS004G038082F04LogH2_exact hBridge32
theorem q11EdgeS004G038082F04LogH0_exact : hsum (q11EdgeS004G038082F04LogY ^ 2) 0 6 = q11EdgeS004G038082F04LogH0 := by
  have hBridge1 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt2 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge6 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge8 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F04LogH0 = N3.frac (745162650484579054886267084527467135974805065478587801394811158816180825278931595803372898808239483531447429473667436766680516) (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F04LogH1 = N3.frac (41805354114620338391034693259833504659618425685464965105325705477340473712774682036908911648431354209) (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875) := rfl
  have hInt19 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58420180730085596628649 : Int) * (41805354114620338391034693259833504659618425685464965105325705477340473712774682036908911648431354209 : Int) * (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 : Int) = (2442276342861347701509693293226466306714043153148854965065707947396001701628048892177033269794684276910635721639595956133641 : Int) * 5957143044115642068666025 * 124677277117823019484170888093028772728538778213942990747221462427036843199200931045912504435913671875 := rfl
  have hBridge23 : ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH1) = N3.frac (2442276342861347701509693293226466306714043153148854965065707947396001701628048892177033269794684276910635721639595956133641) (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 + (2442276342861347701509693293226466306714043153148854965065707947396001701628048892177033269794684276910635721639595956133641 : Int) * 1) * (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 : Int) = (745162650484579054886267084527467135974805065478587801394811158816180825278931595803372898808239483531447429473667436766680516 : Int) * 1 * 742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH1)) = N3.frac (745162650484579054886267084527467135974805065478587801394811158816180825278931595803372898808239483531447429473667436766680516) (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (745162650484579054886267084527467135974805065478587801394811158816180825278931595803372898808239483531447429473667436766680516 : Int) * 742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 = (745162650484579054886267084527467135974805065478587801394811158816180825278931595803372898808239483531447429473667436766680516 : Int) * 742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F04LogY ^ 2) * q11EdgeS004G038082F04LogH1)) = q11EdgeS004G038082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 0 5 q11EdgeS004G038082F04LogH1 q11EdgeS004G038082F04LogH0 q11EdgeS004G038082F04LogH1_exact hBridge32
theorem q11EdgeS004G038082F04LogP0_exact : (q11EdgeS004G038082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F04LogP0 := by
  have hBridge1 : q11EdgeS004G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082F04LogP1_exact : (q11EdgeS004G038082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F04LogP1 := by
  have hBridge1 : q11EdgeS004G038082F04LogP1 = N3.frac (58420180730085596628649) (5957143044115642068666025) := rfl
  have hBridge2 : q11EdgeS004G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt4 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge8 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge10 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (58420180730085596628649 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 1 * 5957143044115642068666025 := rfl
  have hBridge15 : (q11EdgeS004G038082F04LogP0 * (q11EdgeS004G038082F04LogY ^ 2)) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58420180730085596628649 : Int) * 5957143044115642068666025 = (58420180730085596628649 : Int) * 5957143044115642068666025 := rfl
  have hBridge19 : (q11EdgeS004G038082F04LogP0 * (q11EdgeS004G038082F04LogY ^ 2)) = q11EdgeS004G038082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 0 q11EdgeS004G038082F04LogP0 q11EdgeS004G038082F04LogP1 q11EdgeS004G038082F04LogP0_exact hBridge19
theorem q11EdgeS004G038082F04LogP2_exact : (q11EdgeS004G038082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F04LogP2 := by
  have hBridge1 : q11EdgeS004G038082F04LogP2 = N3.frac (3412917516535864473931113878250376074807565201) (35487553248055378625908535463805557641122989300625) := rfl
  have hBridge2 : q11EdgeS004G038082F04LogP1 = N3.frac (58420180730085596628649) (5957143044115642068666025) := rfl
  have hBridge3 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt4 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge8 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge10 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge9.trans hBridge8
  have hInt11 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35487553248055378625908535463805557641122989300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58420180730085596628649 : Int) * (58420180730085596628649 : Int) * (35487553248055378625908535463805557641122989300625 : Int) = (3412917516535864473931113878250376074807565201 : Int) * 5957143044115642068666025 * 5957143044115642068666025 := rfl
  have hBridge15 : (q11EdgeS004G038082F04LogP1 * (q11EdgeS004G038082F04LogY ^ 2)) = N3.frac (3412917516535864473931113878250376074807565201) (35487553248055378625908535463805557641122989300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35487553248055378625908535463805557641122989300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35487553248055378625908535463805557641122989300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3412917516535864473931113878250376074807565201 : Int) * 35487553248055378625908535463805557641122989300625 = (3412917516535864473931113878250376074807565201 : Int) * 35487553248055378625908535463805557641122989300625 := rfl
  have hBridge19 : (q11EdgeS004G038082F04LogP1 * (q11EdgeS004G038082F04LogY ^ 2)) = q11EdgeS004G038082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 1 q11EdgeS004G038082F04LogP1 q11EdgeS004G038082F04LogP2 q11EdgeS004G038082F04LogP1_exact hBridge19
theorem q11EdgeS004G038082F04LogP3_exact : (q11EdgeS004G038082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F04LogP3 := by
  have hBridge1 : q11EdgeS004G038082F04LogP3 = N3.frac (199383258132900100327114634045863459776569486652398674132645852043449) (211404430984336559377618148833295736439563410228498404455495087641448765625) := rfl
  have hBridge2 : q11EdgeS004G038082F04LogP2 = N3.frac (3412917516535864473931113878250376074807565201) (35487553248055378625908535463805557641122989300625) := rfl
  have hBridge3 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt4 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge8 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge10 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge9.trans hBridge8
  have hInt11 : (35487553248055378625908535463805557641122989300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211404430984336559377618148833295736439563410228498404455495087641448765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3412917516535864473931113878250376074807565201 : Int) * (58420180730085596628649 : Int) * (211404430984336559377618148833295736439563410228498404455495087641448765625 : Int) = (199383258132900100327114634045863459776569486652398674132645852043449 : Int) * 35487553248055378625908535463805557641122989300625 * 5957143044115642068666025 := rfl
  have hBridge15 : (q11EdgeS004G038082F04LogP2 * (q11EdgeS004G038082F04LogY ^ 2)) = N3.frac (199383258132900100327114634045863459776569486652398674132645852043449) (211404430984336559377618148833295736439563410228498404455495087641448765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211404430984336559377618148833295736439563410228498404455495087641448765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211404430984336559377618148833295736439563410228498404455495087641448765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199383258132900100327114634045863459776569486652398674132645852043449 : Int) * 211404430984336559377618148833295736439563410228498404455495087641448765625 = (199383258132900100327114634045863459776569486652398674132645852043449 : Int) * 211404430984336559377618148833295736439563410228498404455495087641448765625 := rfl
  have hBridge19 : (q11EdgeS004G038082F04LogP2 * (q11EdgeS004G038082F04LogY ^ 2)) = q11EdgeS004G038082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 2 q11EdgeS004G038082F04LogP2 q11EdgeS004G038082F04LogP3 q11EdgeS004G038082F04LogP2_exact hBridge19
theorem q11EdgeS004G038082F04LogP4_exact : (q11EdgeS004G038082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F04LogP4 := by
  have hBridge1 : q11EdgeS004G038082F04LogP4 = N3.frac (11648005974677332754850398599364269303806352136637506597701676600917962441702963301866170401) (1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625) := rfl
  have hBridge2 : q11EdgeS004G038082F04LogP3 = N3.frac (199383258132900100327114634045863459776569486652398674132645852043449) (211404430984336559377618148833295736439563410228498404455495087641448765625) := rfl
  have hBridge3 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt4 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge8 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge10 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge9.trans hBridge8
  have hInt11 : (211404430984336559377618148833295736439563410228498404455495087641448765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199383258132900100327114634045863459776569486652398674132645852043449 : Int) * (58420180730085596628649 : Int) * (1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625 : Int) = (11648005974677332754850398599364269303806352136637506597701676600917962441702963301866170401 : Int) * 211404430984336559377618148833295736439563410228498404455495087641448765625 * 5957143044115642068666025 := rfl
  have hBridge15 : (q11EdgeS004G038082F04LogP3 * (q11EdgeS004G038082F04LogY ^ 2)) = N3.frac (11648005974677332754850398599364269303806352136637506597701676600917962441702963301866170401) (1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11648005974677332754850398599364269303806352136637506597701676600917962441702963301866170401 : Int) * 1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625 = (11648005974677332754850398599364269303806352136637506597701676600917962441702963301866170401 : Int) * 1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625 := rfl
  have hBridge19 : (q11EdgeS004G038082F04LogP3 * (q11EdgeS004G038082F04LogY ^ 2)) = q11EdgeS004G038082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 3 q11EdgeS004G038082F04LogP3 q11EdgeS004G038082F04LogP4 q11EdgeS004G038082F04LogP3_exact hBridge19
theorem q11EdgeS004G038082F04LogP5_exact : (q11EdgeS004G038082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F04LogP5 := by
  have hBridge1 : q11EdgeS004G038082F04LogP5 = N3.frac (680478614185766613014624859236814209555217781831461932020346438009408207596532672475215398960309286206510152418249) (7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625) := rfl
  have hBridge2 : q11EdgeS004G038082F04LogP4 = N3.frac (11648005974677332754850398599364269303806352136637506597701676600917962441702963301866170401) (1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625) := rfl
  have hBridge3 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt4 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge8 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge10 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge9.trans hBridge8
  have hInt11 : (1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11648005974677332754850398599364269303806352136637506597701676600917962441702963301866170401 : Int) * (58420180730085596628649 : Int) * (7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625 : Int) = (680478614185766613014624859236814209555217781831461932020346438009408207596532672475215398960309286206510152418249 : Int) * 1259366435533565853375463516091199724530694729433767583305267297242796395951524556019318226625390625 * 5957143044115642068666025 := rfl
  have hBridge15 : (q11EdgeS004G038082F04LogP4 * (q11EdgeS004G038082F04LogY ^ 2)) = N3.frac (680478614185766613014624859236814209555217781831461932020346438009408207596532672475215398960309286206510152418249) (7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (680478614185766613014624859236814209555217781831461932020346438009408207596532672475215398960309286206510152418249 : Int) * 7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625 = (680478614185766613014624859236814209555217781831461932020346438009408207596532672475215398960309286206510152418249 : Int) * 7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625 := rfl
  have hBridge19 : (q11EdgeS004G038082F04LogP4 * (q11EdgeS004G038082F04LogY ^ 2)) = q11EdgeS004G038082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 4 q11EdgeS004G038082F04LogP4 q11EdgeS004G038082F04LogP5 q11EdgeS004G038082F04LogP4_exact hBridge19
theorem q11EdgeS004G038082F04LogP6_exact : (q11EdgeS004G038082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F04LogP6 := by
  have hBridge1 : q11EdgeS004G038082F04LogP6 = N3.frac (39753683623690674001156399618041091326130053212548820912675362091821294604501418860465873160926179153042711181515558037584563248983815601) (44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625) := rfl
  have hBridge2 : q11EdgeS004G038082F04LogP5 = N3.frac (680478614185766613014624859236814209555217781831461932020346438009408207596532672475215398960309286206510152418249) (7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625) := rfl
  have hBridge3 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hInt4 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge8 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge10 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge9.trans hBridge8
  have hInt11 : (7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (680478614185766613014624859236814209555217781831461932020346438009408207596532672475215398960309286206510152418249 : Int) * (58420180730085596628649 : Int) * (44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625 : Int) = (39753683623690674001156399618041091326130053212548820912675362091821294604501418860465873160926179153042711181515558037584563248983815601 : Int) * 7502226001431491991765226174083239087556474972984231782118640917866513369467712595062584500388331305601381755070988291015625 * 5957143044115642068666025 := rfl
  have hBridge15 : (q11EdgeS004G038082F04LogP5 * (q11EdgeS004G038082F04LogY ^ 2)) = N3.frac (39753683623690674001156399618041091326130053212548820912675362091821294604501418860465873160926179153042711181515558037584563248983815601) (44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39753683623690674001156399618041091326130053212548820912675362091821294604501418860465873160926179153042711181515558037584563248983815601 : Int) * 44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625 = (39753683623690674001156399618041091326130053212548820912675362091821294604501418860465873160926179153042711181515558037584563248983815601 : Int) * 44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625 := rfl
  have hBridge19 : (q11EdgeS004G038082F04LogP5 * (q11EdgeS004G038082F04LogY ^ 2)) = q11EdgeS004G038082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04LogY ^ 2) 5 q11EdgeS004G038082F04LogP5 q11EdgeS004G038082F04LogP6 q11EdgeS004G038082F04LogP5_exact hBridge19
def q11EdgeS004G038082F04LogPositive : QI := ⟨((2014550049189 : Rat) / 549755813888), ((1007275024595 : Rat) / 274877906944)⟩
theorem q11EdgeS004G038082F04LogPositive_exact : logPos q11EdgeS004G038082F04LogArgument q11EdgeS004G038082F04LogK = q11EdgeS004G038082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082F04LogArgument q11EdgeS004G038082F04LogK q11EdgeS004G038082F04LogDown q11EdgeS004G038082F04LogUp q11EdgeS004G038082F04LogY q11EdgeS004G038082F04LogH0 q11EdgeS004G038082F04LogP6 q11EdgeS004G038082F04LogPositive
    q11EdgeS004G038082F04LogDown_exact q11EdgeS004G038082F04LogUp_exact q11EdgeS004G038082F04LogY_exact q11EdgeS004G038082F04LogH0_exact q11EdgeS004G038082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F04LogDown = N3.frac (1341214297869) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082F04LogUp = N3.frac (670607148935) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G038082F04LogY = N3.frac (241702670093) (2440725925645) := rfl
  have hBridge7 : q11EdgeS004G038082F04LogH0 = N3.frac (745162650484579054886267084527467135974805065478587801394811158816180825278931595803372898808239483531447429473667436766680516) (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875) := rfl
  have hBridge8 : q11EdgeS004G038082F04LogP6 = N3.frac (39753683623690674001156399618041091326130053212548820912675362091821294604501418860465873160926179153042711181515558037584563248983815601) (44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1341214297869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341214297868 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2440725925645 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2440725925644 rfl
  have hInt15 : (0 : Int) * 2440725925645 ≤ (241702670093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241702670093 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G038082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241702670093 : Int) * (745162650484579054886267084527467135974805065478587801394811158816180825278931595803372898808239483531447429473667436766680516 : Int) * (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 : Int) = (180107802275699677887153152767827333963417880701356370516064246761382382442626078203976663057304980758138144636846725099613919373479007988 : Int) * 2440725925645 * 742720374141717707184757391234240669668091022325438946429745450868784823577303546911195865538444799254536793752027840810546875 := rfl
  have hBridge21 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0) = N3.frac (180107802275699677887153152767827333963417880701356370516064246761382382442626078203976663057304980758138144636846725099613919373479007988) (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (180107802275699677887153152767827333963417880701356370516064246761382382442626078203976663057304980758138144636846725099613919373479007988 : Int) * (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 : Int) = (360215604551399355774306305535654667926835761402712741032128493522764764885252156407953326114609961516276289273693450199227838746958015976 : Int) * 1 * 1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) = N3.frac (360215604551399355774306305535654667926835761402712741032128493522764764885252156407953326114609961516276289273693450199227838746958015976) (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (109080516541155159025085344735849176354404185004506677821578610021779026350627421065639413880682256557382843886043330445311128848594282491861475431616807861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241702670093 : Int) * (39753683623690674001156399618041091326130053212548820912675362091821294604501418860465873160926179153042711181515558037584563248983815601 : Int) * (109080516541155159025085344735849176354404185004506677821578610021779026350627421065639413880682256557382843886043330445311128848594282491861475431616807861328125 : Int) = (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893 : Int) * 2440725925645 * 44691833439811119495691501150883279986500110377290357428487727265159623469234655639585202911772980278106920836129671751656217020260487671836181640625 := rfl
  have hBridge31 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) = N3.frac (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893) (109080516541155159025085344735849176354404185004506677821578610021779026350627421065639413880682256557382843886043330445311128848594282491861475431616807861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2440725925645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241702670093 : Int) * (241702670093 : Int) * (5957143044115642068666025 : Int) = (58420180730085596628649 : Int) * 2440725925645 * 2440725925645 := rfl
  have hBridge36 : (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) = N3.frac (58420180730085596628649) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G038082F04LogY ^ 2) = (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogY) := pow_two q11EdgeS004G038082F04LogY
  have hBridge38 : (q11EdgeS004G038082F04LogY ^ 2) = N3.frac (58420180730085596628649) (5957143044115642068666025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5957143044115642068666025 - (58420180730085596628649 : Int) * 1) * (5957143044115642068666025 : Int) = (5898722863385556472037376 : Int) * 1 * 5957143044115642068666025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2)) = N3.frac (5898722863385556472037376) (5957143044115642068666025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (109080516541155159025085344735849176354404185004506677821578610021779026350627421065639413880682256557382843886043330445311128848594282491861475431616807861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5957143044115642068666025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (108010791768176941010007898542654491829997605268439280257234615895349877053010562777494335713259198885396222068035565323678371002670255715522544717004800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5898722863385556472037376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893 : Int) * 5957143044115642068666025 * (108010791768176941010007898542654491829997605268439280257234615895349877053010562777494335713259198885396222068035565323678371002670255715522544717004800000000000 : Int) = (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893 : Int) * 109080516541155159025085344735849176354404185004506677821578610021779026350627421065639413880682256557382843886043330445311128848594282491861475431616807861328125 * (5898722863385556472037376 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))) = N3.frac (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893) (108010791768176941010007898542654491829997605268439280257234615895349877053010562777494335713259198885396222068035565323678371002670255715522544717004800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (108010791768176941010007898542654491829997605268439280257234615895349877053010562777494335713259198885396222068035565323678371002670255715522544717004800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893 : Int) * (54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000 : Int) = (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893 : Int) * 1 * 108010791768176941010007898542654491829997605268439280257234615895349877053010562777494335713259198885396222068035565323678371002670255715522544717004800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2)))) = N3.frac (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893) (54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G038082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G038082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G038082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G038082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((670607148935 : Int) * 1099511627776 - (1341214297869 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G038082F04LogUp - q11EdgeS004G038082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1341214297869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1341214297869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1341214297869 : Int) = (1 : Int) * 1099511627776 * (1341214297869 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G038082F04LogUp - q11EdgeS004G038082F04LogDown) / q11EdgeS004G038082F04LogDown) = N3.frac (1) (1341214297869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1782178064174919526665130325953799115194960486929248124244371162273272971374674285828656539268776781609037664122586827840693121544059219306121987830579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((360215604551399355774306305535654667926835761402712741032128493522764764885252156407953326114609961516276289273693450199227838746958015976 : Int) * 54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000 - (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893 : Int) * 1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375) * (1782178064174919526665130325953799115194960486929248124244371162273272971374674285828656539268776781609037664122586827840693121544059219306121987830579200000000000 : Int) = (354135337052281199843399974199899170371240035362794925045624452887943290700809825497574369393355574178771489744965578035395508310080210086686370689281823211997027 : Int) * 1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 * 54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) = N3.frac (354135337052281199843399974199899170371240035362794925045624452887943290700809825497574369393355574178771489744965578035395508310080210086686370689281823211997027) (1782178064174919526665130325953799115194960486929248124244371162273272971374674285828656539268776781609037664122586827840693121544059219306121987830579200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G038082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1782178064174919526665130325953799115194960486929248124244371162273272971374674285828656539268776781609037664122586827840693121544059219306121987830579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((354135337052281199843399974199899170371240035362794925045624452887943290700809825497574369393355574178771489744965578035395508310080210086686370689281823211997027 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1782178064174919526665130325953799115194960486929248124244371162273272971374674285828656539268776781609037664122586827840693121544059219306121987830579200000000000) * (3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 : Int) = (12755261404776201017423489079852715659853126269565401933418820485330190208969120320369698184348667843591896906782513472565720988665853081631924952062056556710900235530511 : Int) * 1782178064174919526665130325953799115194960486929248124244371162273272971374674285828656539268776781609037664122586827840693121544059219306121987830579200000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) + ((q11EdgeS004G038082F04LogK : Rat) * L2.lo)) = N3.frac (12755261404776201017423489079852715659853126269565401933418820485330190208969120320369698184348667843591896906782513472565720988665853081631924952062056556710900235530511) (3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((360215604551399355774306305535654667926835761402712741032128493522764764885252156407953326114609961516276289273693450199227838746958015976 : Int) * 54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000 + (9608571477878403737182317557375057107717296122045222468712512205688800743303967355581590940900523378154896577844137164105096185558627399704849520893 : Int) * 1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375) * (356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000 : Int) = (70827067410583073112187989769310640666005357826380853317935887514175663301277057269326486247764791836174184857584760241906644272582229286986648019532468656075193 : Int) * 1812776872672444673278804050754947467494356135385371332955674033533442707962042219747970209530217638994265521896128604358132728563037109375 * 54005395884088470505003949271327245914998802634219640128617307947674938526505281388747167856629599442698111034017782661839185501335127857761272358502400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) = N3.frac (70827067410583073112187989769310640666005357826380853317935887514175663301277057269326486247764791836174184857584760241906644272582229286986648019532468656075193) (356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1341214297869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((70827067410583073112187989769310640666005357826380853317935887514175663301277057269326486247764791836174184857584760241906644272582229286986648019532468656075193 : Int) * 1341214297869 + (1 : Int) * 356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000) * (356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000 : Int) = (70827067410848829012196891947174384443728573134603531766270637149823169971925805429428430572652302105181188242186111230641253143484955367526142059739828656075193 : Int) * 356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000 * 1341214297869 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) + ((q11EdgeS004G038082F04LogUp - q11EdgeS004G038082F04LogDown) / q11EdgeS004G038082F04LogDown)) = N3.frac (70827067410848829012196891947174384443728573134603531766270637149823169971925805429428430572652302105181188242186111230641253143484955367526142059739828656075193) (356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G038082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((70827067410848829012196891947174384443728573134603531766270637149823169971925805429428430572652302105181188242186111230641253143484955367526142059739828656075193 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000) * (3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 : Int) = (12755261404780034894818987860823120639307674085854448279828397702704836302289513010723085192799408679092439356318272968709970882665770075557994884126778463282989196349169 : Int) * 356435612834983905333026065190759823038992097385849624848874232454654594274934857165731307853755356321807532824517365568138624308811843861224397566115840000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) + ((q11EdgeS004G038082F04LogUp - q11EdgeS004G038082F04LogDown) / q11EdgeS004G038082F04LogDown)) + ((q11EdgeS004G038082F04LogK : Rat) * L2.hi)) = N3.frac (12755261404780034894818987860823120639307674085854448279828397702704836302289513010723085192799408679092439356318272968709970882665770075557994884126778463282989196349169) (3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4029100098378 : Int) * 3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 ≤ (12755261404776201017423489079852715659853126269565401933418820485330190208969120320369698184348667843591896906782513472565720988665853081631924952062056556710900235530511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224939373957756033557299087351773247055240642197117337163150097482455458432816991141852816952710396931056813105724236889950036389122120148405410530774610493940523073536 rfl
  have hInt114 : (12755261404776201017423489079852715659853126269565401933418820485330190208969120320369698184348667843591896906782513472565720988665853081631924952062056556710900235530511 : Int) * 1099511627776 < ((4029100098378 : Int)+1) * 3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255877157633883666960533580526740649809916558836570405501637328832530813783343723367241986306619254649094874633703161236403716626618542558864096950825389506059476926463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) + ((q11EdgeS004G038082F04LogK : Rat) * L2.lo))) = N3.frac (4029100098378) 1099511627776 := root129_rdn_cert (4029100098378 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4029100098380 : Int)-1) * 3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 < (12755261404780034894818987860823120639307674085854448279828397702704836302289513010723085192799408679092439356318272968709970882665770075557994884126778463282989196349169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2959515618184592333233138261478965444185639500663249066060077969791636852201138613197881968009057165400164251380093493127785883911237464333255982892900208896883654918143 rfl
  have hInt118 : (12755261404780034894818987860823120639307674085854448279828397702704836302289513010723085192799408679092439356318272968709970882665770075557994884126778463282989196349169 : Int) * 1099511627776 ≤ (4029100098380 : Int) * 3480816531591639700517832667878513896865157201033687742664787426314986272216160714509094803259329651580151687739427398126353753015740662707269507481600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 521300913407047367284694406399548452679517700370438676604709456523349420015022101311212835250272486179987436359333904998567869104503198374013524588699791103116345081856 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) + ((q11EdgeS004G038082F04LogUp - q11EdgeS004G038082F04LogDown) / q11EdgeS004G038082F04LogDown)) + ((q11EdgeS004G038082F04LogK : Rat) * L2.hi))) = N3.frac (4029100098380) 1099511627776 := root129_rup_cert (4029100098380 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G038082F04LogPositive.lo = N3.frac (2014550049189) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G038082F04LogPositive.hi = N3.frac (1007275024595) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4029100098378 : Int) * 549755813888 = (2014550049189 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) + ((q11EdgeS004G038082F04LogK : Rat) * L2.lo))) = q11EdgeS004G038082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4029100098380 : Int) * 274877906944 = (1007275024595 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082F04LogY * q11EdgeS004G038082F04LogP6) / ((1 : Rat) - (q11EdgeS004G038082F04LogY ^ 2))))) + ((q11EdgeS004G038082F04LogUp - q11EdgeS004G038082F04LogDown) / q11EdgeS004G038082F04LogDown)) + ((q11EdgeS004G038082F04LogK : Rat) * L2.hi))) = q11EdgeS004G038082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G038082F04LogValue : QI := ⟨((2014550049189 : Rat) / 549755813888), ((1007275024595 : Rat) / 274877906944)⟩
theorem q11EdgeS004G038082F04LogValue_exact : logI q11EdgeS004G038082F04LogArgument = q11EdgeS004G038082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082F04LogArgument q11EdgeS004G038082F04LogK q11EdgeS004G038082F04LogPositive q11EdgeS004G038082F04LogValue q11EdgeS004G038082F04LogK_exact q11EdgeS004G038082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F04LogArgument = N3.frac (3112994444401118878377064896261451107112361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (3112994444401118878377064896261451107112361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3112994444401118878377064896261451107112360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F04LogPositive.lo = N3.frac (2014550049189) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G038082F04LogPositive.hi = N3.frac (1007275024595) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G038082F04LogValue.lo = N3.frac (2014550049189) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G038082F04LogValue.hi = N3.frac (1007275024595) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2014550049189 : Int) * 549755813888 = (2014550049189 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G038082F04LogPositive.lo = q11EdgeS004G038082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1007275024595 : Int) * 274877906944 = (1007275024595 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G038082F04LogPositive.hi = q11EdgeS004G038082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082F04AtanMagnitude : Rat := ((1739704417426807075981 : Rat) / 293977863770000000000)
def q11EdgeS004G038082F04AtanReduced : Rat := ((293977863770000000000 : Rat) / 1739704417426807075981)
def q11EdgeS004G038082F04AtanRatio : Rat := ((-563792962346807075981 : Rat) / 7252795533477228303924)
def q11EdgeS004G038082F04AtanDown : Rat := ((-42735033333 : Rat) / 549755813888)
def q11EdgeS004G038082F04AtanUp : Rat := ((-85470066665 : Rat) / 1099511627776)
def q11EdgeS004G038082F04AtanIndex : Nat := 1
theorem q11EdgeS004G038082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082F04AtanArgument = q11EdgeS004G038082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082F04AtanArgument = N3.frac (1739704417426807075981) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (1739704417426807075981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1739704417426807075981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082F04AtanMagnitude = N3.frac (1739704417426807075981) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1739704417426807075981 : Int) * 293977863770000000000 = (1739704417426807075981 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082F04AtanArgument = q11EdgeS004G038082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082F04AtanMagnitude = q11EdgeS004G038082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G038082F04AtanMagnitude = N3.frac (1739704417426807075981) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (1 : Int) * 293977863770000000000 < (1739704417426807075981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1445726553656807075980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293977863770000000000 * (1739704417426807075981 : Int) = (293977863770000000000 : Int) * 1 * (1739704417426807075981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082F04AtanMagnitude) = N3.frac (293977863770000000000) (1739704417426807075981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082F04AtanReduced = N3.frac (293977863770000000000) (1739704417426807075981) := rfl
  have hInt14 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293977863770000000000 : Int) * 1739704417426807075981 = (293977863770000000000 : Int) * 1739704417426807075981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082F04AtanMagnitude) = q11EdgeS004G038082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082F04AtanIndex_exact : atIdx q11EdgeS004G038082F04AtanReduced = q11EdgeS004G038082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G038082F04AtanReduced = N3.frac (293977863770000000000) (1739704417426807075981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1739704417426807075981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1739704417426807075980 rfl
  have hInt12 : (1 : Int) * 1739704417426807075981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 612118492733192924019 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1739704417426807075981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1739704417426807075980 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (293977863770000000000 : Int) * 8 < (3 : Int) * 1739704417426807075981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2867290342120421227942 rfl
  have hBridge25 : q11EdgeS004G038082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G038082F04AtanIndex]
theorem q11EdgeS004G038082F04AtanRatio_exact : (q11EdgeS004G038082F04AtanReduced - (q11EdgeS004G038082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082F04AtanReduced * ((q11EdgeS004G038082F04AtanIndex : Rat) / 4)) = q11EdgeS004G038082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G038082F04AtanReduced = N3.frac (293977863770000000000) (1739704417426807075981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G038082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G038082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6958817669707228303924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293977863770000000000 : Int) * 4 - (1 : Int) * 1739704417426807075981) * (6958817669707228303924 : Int) = (-563792962346807075981 : Int) * 1739704417426807075981 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082F04AtanReduced - ((q11EdgeS004G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-563792962346807075981) (6958817669707228303924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293977863770000000000 : Int) * (1 : Int) * (1739704417426807075981 : Int) = (73494465942500000000 : Int) * 1739704417426807075981 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082F04AtanReduced * ((q11EdgeS004G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (73494465942500000000) (1739704417426807075981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1739704417426807075981 + (73494465942500000000 : Int) * 1) * (1739704417426807075981 : Int) = (1813198883369307075981 : Int) * 1 * 1739704417426807075981 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082F04AtanReduced * ((q11EdgeS004G038082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1813198883369307075981) (1739704417426807075981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6958817669707228303924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1739704417426807075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7252795533477228303924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1813198883369307075981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-563792962346807075981 : Int) * 1739704417426807075981 * (7252795533477228303924 : Int) = (-563792962346807075981 : Int) * 6958817669707228303924 * (1813198883369307075981 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082F04AtanReduced - ((q11EdgeS004G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F04AtanReduced * ((q11EdgeS004G038082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-563792962346807075981) (7252795533477228303924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082F04AtanRatio = N3.frac (-563792962346807075981) (7252795533477228303924) := rfl
  have hInt35 : (7252795533477228303924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7252795533477228303924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-563792962346807075981 : Int) * 7252795533477228303924 = (-563792962346807075981 : Int) * 7252795533477228303924 := rfl
  have hBridge38 : ((q11EdgeS004G038082F04AtanReduced - ((q11EdgeS004G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F04AtanReduced * ((q11EdgeS004G038082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082F04AtanDown_exact : rdn q11EdgeS004G038082F04AtanRatio = q11EdgeS004G038082F04AtanDown := by
  have hBridge1 : q11EdgeS004G038082F04AtanRatio = N3.frac (-563792962346807075981) (7252795533477228303924) := rfl
  have hInt2 : 0 < (7252795533477228303924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-85470066666 : Int) * 7252795533477228303924 ≤ (-563792962346807075981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2574812781182167349128 rfl
  have hInt4 : (-563792962346807075981 : Int) * 1099511627776 < ((-85470066666 : Int)+1) * 7252795533477228303924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4677982752295060954795 rfl
  have hBridge5 : (rdn q11EdgeS004G038082F04AtanRatio) = N3.frac (-85470066666) 1099511627776 := root129_rdn_cert (-85470066666 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85470066666 : Int) * 549755813888 = (-42735033333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082F04AtanRatio) = q11EdgeS004G038082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082F04AtanUp_exact : rup q11EdgeS004G038082F04AtanRatio = q11EdgeS004G038082F04AtanUp := by
  have hBridge1 : q11EdgeS004G038082F04AtanRatio = N3.frac (-563792962346807075981) (7252795533477228303924) := rfl
  have hInt2 : 0 < (7252795533477228303924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-85470066665 : Int)-1) * 7252795533477228303924 < (-563792962346807075981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2574812781182167349127 rfl
  have hInt4 : (-563792962346807075981 : Int) * 1099511627776 ≤ (-85470066665 : Int) * 7252795533477228303924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4677982752295060954796 rfl
  have hBridge5 : (rup q11EdgeS004G038082F04AtanRatio) = N3.frac (-85470066665) 1099511627776 := root129_rup_cert (-85470066665 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F04AtanUp = N3.frac (-85470066665) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85470066665 : Int) * 1099511627776 = (-85470066665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082F04AtanRatio) = q11EdgeS004G038082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082F04AtanH0 : Rat := ((968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G038082F04AtanH1 : Rat := ((3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G038082F04AtanH2 : Rat := ((2116605697911177461327546544898648708173022209166597866099242548092897893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G038082F04AtanH3 : Rat := ((1000083396759673541657716849573918474368756113495 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G038082F04AtanH4 : Rat := ((3308109456274476640641983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G038082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F04AtanP1 : Rat := ((1826283073972621088889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G038082F04AtanP2 : Rat := ((3335309866278886192107609934345624039254321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G038082F04AtanP3 : Rat := ((6091219955239016063861949488299864926718568637140185170618339369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G038082F04AtanP4 : Rat := ((11124291904097281692133143003553426937737038327174433722696661760560100423509717171041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G038082F04AtanP5 : Rat := ((20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G038082F04AtanP6 : Rat := ((37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G038082F04AtanH6_exact : hsum (-q11EdgeS004G038082F04AtanDown ^ 2) 6 0 = q11EdgeS004G038082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge8 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (-1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082F04AtanH5_exact : hsum (-q11EdgeS004G038082F04AtanDown ^ 2) 5 1 = q11EdgeS004G038082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge8 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (-1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1826283073972621088889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH6)) = q11EdgeS004G038082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F04AtanDown ^ 2) 5 0 q11EdgeS004G038082F04AtanH6 q11EdgeS004G038082F04AtanH5 q11EdgeS004G038082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ada3c37b9206c24 : q11EdgeS004G038082F04AtanH4 = N3.frac (3308109456274476640641983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanH4_exact : hsum (-q11EdgeS004G038082F04AtanDown ^ 2) 4 2 = q11EdgeS004G038082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge8 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (-1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F04AtanH4 = N3.frac (3308109456274476640641983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7ada3c37b9206c24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1826283073972621088889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1826283073972621088889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH5) = N3.frac (-1826283073972621088889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1826283073972621088889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308109456274476640641983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH5)) = N3.frac (3308109456274476640641983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308109456274476640641983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308109456274476640641983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH5)) = q11EdgeS004G038082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F04AtanDown ^ 2) 4 1 q11EdgeS004G038082F04AtanH5 q11EdgeS004G038082F04AtanH4 q11EdgeS004G038082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7c5e11fd0f864fe : q11EdgeS004G038082F04AtanH3 = N3.frac (1000083396759673541657716849573918474368756113495) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanH3_exact : hsum (-q11EdgeS004G038082F04AtanDown ^ 2) 3 3 = q11EdgeS004G038082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge8 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (-1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F04AtanH3 = N3.frac (1000083396759673541657716849573918474368756113495) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7c5e11fd0f864fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F04AtanH4 = N3.frac (3308109456274476640641983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7ada3c37b9206c24
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1826283073972621088889 : Int) * (3308109456274476640641983 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-671282700760316372473781845503728806385358543 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH4) = N3.frac (-671282700760316372473781845503728806385358543) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-671282700760316372473781845503728806385358543 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000083396759673541657716849573918474368756113495 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH4)) = N3.frac (1000083396759673541657716849573918474368756113495) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000083396759673541657716849573918474368756113495 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000083396759673541657716849573918474368756113495 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH4)) = q11EdgeS004G038082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F04AtanDown ^ 2) 3 2 q11EdgeS004G038082F04AtanH4 q11EdgeS004G038082F04AtanH3 q11EdgeS004G038082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a314c4f961d8345 : q11EdgeS004G038082F04AtanH2 = N3.frac (2116605697911177461327546544898648708173022209166597866099242548092897893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanH2_exact : hsum (-q11EdgeS004G038082F04AtanDown ^ 2) 2 4 = q11EdgeS004G038082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge8 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (-1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F04AtanH2 = N3.frac (2116605697911177461327546544898648708173022209166597866099242548092897893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a314c4f961d8345
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F04AtanH3 = N3.frac (1000083396759673541657716849573918474368756113495) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7c5e11fd0f864fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1826283073972621088889 : Int) * (1000083396759673541657716849573918474368756113495 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1826435380063237040471652136535026236383870852376238578162982567457055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH3) = N3.frac (-1826435380063237040471652136535026236383870852376238578162982567457055) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1826435380063237040471652136535026236383870852376238578162982567457055 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2116605697911177461327546544898648708173022209166597866099242548092897893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH3)) = N3.frac (2116605697911177461327546544898648708173022209166597866099242548092897893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2116605697911177461327546544898648708173022209166597866099242548092897893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2116605697911177461327546544898648708173022209166597866099242548092897893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH3)) = q11EdgeS004G038082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F04AtanDown ^ 2) 2 3 q11EdgeS004G038082F04AtanH3 q11EdgeS004G038082F04AtanH2 q11EdgeS004G038082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_55a9efff7fa4e427 : q11EdgeS004G038082F04AtanH1 = N3.frac (3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanH1_exact : hsum (-q11EdgeS004G038082F04AtanDown ^ 2) 1 5 = q11EdgeS004G038082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge8 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (-1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F04AtanH1 = N3.frac (3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55a9efff7fa4e427
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F04AtanH2 = N3.frac (2116605697911177461327546544898648708173022209166597866099242548092897893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a314c4f961d8345
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1826283073972621088889 : Int) * (2116605697911177461327546544898648708173022209166597866099242548092897893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3865521160369190193772641578808549644299860650541961174748563937436476959567498488017153810877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH2) = N3.frac (-3865521160369190193772641578808549644299860650541961174748563937436476959567498488017153810877) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3865521160369190193772641578808549644299860650541961174748563937436476959567498488017153810877 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH2)) = N3.frac (3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH2)) = q11EdgeS004G038082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F04AtanDown ^ 2) 1 4 q11EdgeS004G038082F04AtanH2 q11EdgeS004G038082F04AtanH1 q11EdgeS004G038082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_17f2e79742af1503 : q11EdgeS004G038082F04AtanH0 = N3.frac (968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanH0_exact : hsum (-q11EdgeS004G038082F04AtanDown ^ 2) 0 6 = q11EdgeS004G038082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge8 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (-1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F04AtanH0 = N3.frac (968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17f2e79742af1503
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F04AtanH1 = N3.frac (3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55a9efff7fa4e427
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1826283073972621088889 : Int) * (3200727689759323608020570188057627335918824016123808946278922351201575703596088956718918864624329 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1948478268067647800036047024077054247449964735351976715583288459016268026780253043007395165149817805166925151300326827 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH1) = N3.frac (-1948478268067647800036047024077054247449964735351976715583288459016268026780253043007395165149817805166925151300326827) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1948478268067647800036047024077054247449964735351976715583288459016268026780253043007395165149817805166925151300326827 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH1)) = N3.frac (968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F04AtanDown ^ 2)) * q11EdgeS004G038082F04AtanH1)) = q11EdgeS004G038082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F04AtanDown ^ 2) 0 5 q11EdgeS004G038082F04AtanH1 q11EdgeS004G038082F04AtanH0 q11EdgeS004G038082F04AtanH1_exact hBridge33
theorem q11EdgeS004G038082F04AtanP0_exact : (q11EdgeS004G038082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b3c1e53fbf398a0 : q11EdgeS004G038082F04AtanP1 = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanP1_exact : (q11EdgeS004G038082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G038082F04AtanP1 = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b3c1e53fbf398a0
  have hBridge2 : q11EdgeS004G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge10 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1826283073972621088889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F04AtanP0 * (q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1826283073972621088889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1826283073972621088889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F04AtanP0 * (q11EdgeS004G038082F04AtanDown ^ 2)) = q11EdgeS004G038082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04AtanDown ^ 2) 0 q11EdgeS004G038082F04AtanP0 q11EdgeS004G038082F04AtanP1 q11EdgeS004G038082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_42c1f4981f03fc14 : q11EdgeS004G038082F04AtanP2 = N3.frac (3335309866278886192107609934345624039254321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanP2_exact : (q11EdgeS004G038082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G038082F04AtanP2 = N3.frac (3335309866278886192107609934345624039254321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_42c1f4981f03fc14
  have hBridge2 : q11EdgeS004G038082F04AtanP1 = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b3c1e53fbf398a0
  have hBridge3 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge10 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1826283073972621088889 : Int) * (1826283073972621088889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3335309866278886192107609934345624039254321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F04AtanP1 * (q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (3335309866278886192107609934345624039254321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3335309866278886192107609934345624039254321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3335309866278886192107609934345624039254321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F04AtanP1 * (q11EdgeS004G038082F04AtanDown ^ 2)) = q11EdgeS004G038082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04AtanDown ^ 2) 1 q11EdgeS004G038082F04AtanP1 q11EdgeS004G038082F04AtanP2 q11EdgeS004G038082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_af0deee1cfd34361 : q11EdgeS004G038082F04AtanP3 = N3.frac (6091219955239016063861949488299864926718568637140185170618339369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanP3_exact : (q11EdgeS004G038082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G038082F04AtanP3 = N3.frac (6091219955239016063861949488299864926718568637140185170618339369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af0deee1cfd34361
  have hBridge2 : q11EdgeS004G038082F04AtanP2 = N3.frac (3335309866278886192107609934345624039254321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_42c1f4981f03fc14
  have hBridge3 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge10 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3335309866278886192107609934345624039254321 : Int) * (1826283073972621088889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6091219955239016063861949488299864926718568637140185170618339369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F04AtanP2 * (q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (6091219955239016063861949488299864926718568637140185170618339369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6091219955239016063861949488299864926718568637140185170618339369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6091219955239016063861949488299864926718568637140185170618339369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F04AtanP2 * (q11EdgeS004G038082F04AtanDown ^ 2)) = q11EdgeS004G038082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04AtanDown ^ 2) 2 q11EdgeS004G038082F04AtanP2 q11EdgeS004G038082F04AtanP3 q11EdgeS004G038082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_60f8eb53436e6df5 : q11EdgeS004G038082F04AtanP4 = N3.frac (11124291904097281692133143003553426937737038327174433722696661760560100423509717171041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanP4_exact : (q11EdgeS004G038082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G038082F04AtanP4 = N3.frac (11124291904097281692133143003553426937737038327174433722696661760560100423509717171041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_60f8eb53436e6df5
  have hBridge2 : q11EdgeS004G038082F04AtanP3 = N3.frac (6091219955239016063861949488299864926718568637140185170618339369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af0deee1cfd34361
  have hBridge3 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge10 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6091219955239016063861949488299864926718568637140185170618339369 : Int) * (1826283073972621088889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11124291904097281692133143003553426937737038327174433722696661760560100423509717171041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F04AtanP3 * (q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (11124291904097281692133143003553426937737038327174433722696661760560100423509717171041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11124291904097281692133143003553426937737038327174433722696661760560100423509717171041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11124291904097281692133143003553426937737038327174433722696661760560100423509717171041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F04AtanP3 * (q11EdgeS004G038082F04AtanDown ^ 2)) = q11EdgeS004G038082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04AtanDown ^ 2) 3 q11EdgeS004G038082F04AtanP3 q11EdgeS004G038082F04AtanP4 q11EdgeS004G038082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_62c0bd042f9afc81 : q11EdgeS004G038082F04AtanP5 = N3.frac (20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanP5_exact : (q11EdgeS004G038082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G038082F04AtanP5 = N3.frac (20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62c0bd042f9afc81
  have hBridge2 : q11EdgeS004G038082F04AtanP4 = N3.frac (11124291904097281692133143003553426937737038327174433722696661760560100423509717171041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_60f8eb53436e6df5
  have hBridge3 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge10 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11124291904097281692133143003553426937737038327174433722696661760560100423509717171041 : Int) * (1826283073972621088889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F04AtanP4 * (q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F04AtanP4 * (q11EdgeS004G038082F04AtanDown ^ 2)) = q11EdgeS004G038082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04AtanDown ^ 2) 4 q11EdgeS004G038082F04AtanP4 q11EdgeS004G038082F04AtanP5 q11EdgeS004G038082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_79782d5f3b6cea3c : q11EdgeS004G038082F04AtanP6 = N3.frac (37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanP6_exact : (q11EdgeS004G038082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G038082F04AtanP6 = N3.frac (37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79782d5f3b6cea3c
  have hBridge2 : q11EdgeS004G038082F04AtanP5 = N3.frac (20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62c0bd042f9afc81
  have hBridge3 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42735033333 : Int) * (-42735033333 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1826283073972621088889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F04AtanDown ^ 2) = (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanDown) := pow_two q11EdgeS004G038082F04AtanDown
  have hBridge10 : (q11EdgeS004G038082F04AtanDown ^ 2) = N3.frac (1826283073972621088889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20316106014383525804537741609665504480813464126540207249443614052928479437637220388930835258963318077663449 : Int) * (1826283073972621088889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F04AtanP5 * (q11EdgeS004G038082F04AtanDown ^ 2)) = N3.frac (37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F04AtanP5 * (q11EdgeS004G038082F04AtanDown ^ 2)) = q11EdgeS004G038082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F04AtanDown ^ 2) 5 q11EdgeS004G038082F04AtanP5 q11EdgeS004G038082F04AtanP6 q11EdgeS004G038082F04AtanP5_exact hBridge19
def q11EdgeS004G038082F04AtanSeries : QI := ⟨((-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093 : Rat) / (5005 * 2 ^ 507)), ((-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G038082F04AtanShifted : QI := ⟨((33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283 : Rat) / (477313995361328125 * 2 ^ 507)), ((33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G038082F04AtanPositive : QI := ⟨((280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659 : Rat) / (477313995361328125 * 2 ^ 507)), ((280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G038082F04AtanValue : QI := ⟨((771525235019 : Rat) / 549755813888), ((192881308755 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_4ec5922529a4e6f1 : q11EdgeS004G038082F04AtanSeries.lo = N3.frac (-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce47b30ffe0ca58a : q11EdgeS004G038082F04AtanSeries.hi = N3.frac (-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanSeries_exact : atser q11EdgeS004G038082F04AtanRatio = q11EdgeS004G038082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082F04AtanRatio q11EdgeS004G038082F04AtanDown q11EdgeS004G038082F04AtanUp q11EdgeS004G038082F04AtanH0 q11EdgeS004G038082F04AtanP6 q11EdgeS004G038082F04AtanSeries
    q11EdgeS004G038082F04AtanDown_exact q11EdgeS004G038082F04AtanUp_exact q11EdgeS004G038082F04AtanH0_exact q11EdgeS004G038082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F04AtanDown = N3.frac (-42735033333) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082F04AtanUp = N3.frac (-85470066665) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082F04AtanH0 = N3.frac (968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17f2e79742af1503
  have hBridge7 : q11EdgeS004G038082F04AtanP6 = N3.frac (37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79782d5f3b6cea3c
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42735033333 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42735033332 rfl
  have hBridge11 : q11EdgeS004G038082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-42735033333 : Int) * (968916954411092319990519501043461589909714810888916629182662661021598316422911016422240125355214503584308388529859619413 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-41406698343666871679735153121078859326496838903861643508379089364452483885269783611697342159585190276040466959575065701425248893529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanH0) = N3.frac (-41406698343666871679735153121078859326496838903861643508379089364452483885269783611697342159585190276040466959575065701425248893529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G038082F04AtanDown) = N3.frac (42735033333) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42735033333) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42735033333 : Int) * (37102960543102000860580050855452412047005069379983410640818436672001787616152174860948620665233460405232833025504259035255318161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1585596255562447789995883159022593993624012402773568696722402781578945981611849801883083944129124564644560806970947749005102443775855260613 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G038082F04AtanDown) * q11EdgeS004G038082F04AtanP6) = N3.frac (1585596255562447789995883159022593993624012402773568696722402781578945981611849801883083944129124564644560806970947749005102443775855260613) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1585596255562447789995883159022593993624012402773568696722402781578945981611849801883083944129124564644560806970947749005102443775855260613 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1585596255562447789995883159022593993624012402773568696722402781578945981611849801883083944129124564644560806970947749005102443775855260613 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G038082F04AtanDown) * q11EdgeS004G038082F04AtanP6) / (13 : Rat)) = N3.frac (1585596255562447789995883159022593993624012402773568696722402781578945981611849801883083944129124564644560806970947749005102443775855260613) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-41406698343666871679735153121078859326496838903861643508379089364452483885269783611697342159585190276040466959575065701425248893529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1585596255562447789995883159022593993624012402773568696722402781578945981611849801883083944129124564644560806970947749005102443775855260613 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanH0) - (((-q11EdgeS004G038082F04AtanDown) * q11EdgeS004G038082F04AtanP6) / (13 : Rat))) = N3.frac (-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-41406698343666871679735153121078859326496838903861643508379089364452483885269783611697342159585190276040466959575065701425248893529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1585596255562447789995883159022593993624012402773568696722402781578945981611849801883083944129124564644560806970947749005102443775855260613 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-162687286881122228246760267714025462703177295820987235750377192062570645378213199036120682494512262089838360406213622438591850925053643020192310573193553083 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanH0) + (((-q11EdgeS004G038082F04AtanDown) * q11EdgeS004G038082F04AtanP6) / (13 : Rat))) = N3.frac (-162687286881122228246760267714025462703177295820987235750377192062570645378213199036120682494512262089838360406213622438591850925053643020192310573193553083) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-85470066665 : Int) * 549755813888 - (-42735033333 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G038082F04AtanUp - q11EdgeS004G038082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-162687286881122228246760267714025462703177295820987235750377192062570645378213199036120682494512262089838360406213622438591850925053643020192310573193553083 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanH0) + (((-q11EdgeS004G038082F04AtanDown) * q11EdgeS004G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F04AtanUp - q11EdgeS004G038082F04AtanDown)) = N3.frac (-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G038082F04AtanSeries.lo = N3.frac (-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ec5922529a4e6f1
  have hBridge53 : q11EdgeS004G038082F04AtanSeries.hi = N3.frac (-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce47b30ffe0ca58a
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanH0) - (((-q11EdgeS004G038082F04AtanDown) * q11EdgeS004G038082F04AtanP6) / (13 : Rat))) = q11EdgeS004G038082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G038082F04AtanDown * q11EdgeS004G038082F04AtanH0) + (((-q11EdgeS004G038082F04AtanDown) * q11EdgeS004G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F04AtanUp - q11EdgeS004G038082F04AtanDown)) = q11EdgeS004G038082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9e3b4e0f387cec73 : q11EdgeS004G038082F04AtanShifted.lo = N3.frac (33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82a6bbc29206c490 : q11EdgeS004G038082F04AtanShifted.hi = N3.frac (33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanShifted_exact : atanS q11EdgeS004G038082F04AtanReduced = q11EdgeS004G038082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082F04AtanReduced q11EdgeS004G038082F04AtanRatio q11EdgeS004G038082F04AtanIndex q11EdgeS004G038082F04AtanSeries q11EdgeS004G038082F04AtanShifted
    q11EdgeS004G038082F04AtanIndex_exact q11EdgeS004G038082F04AtanRatio_exact q11EdgeS004G038082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082F04AtanSeries.lo = N3.frac (-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ec5922529a4e6f1
  have hBridge9 : q11EdgeS004G038082F04AtanSeries.hi = N3.frac (-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce47b30ffe0ca58a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-162687286881123449155877050798823759533209743218362326239927327710467121628355014824526523618859712064475339832128398750413218554820376949074017981744225093 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G038082F04AtanSeries.lo) = N3.frac (33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-162687286879214958777237374511136681680824415283844690132208468843570391400805363885633264656535927611587288956548713528647680985162075989152901653765088443 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G038082F04AtanSeries.hi) = N3.frac (33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082F04AtanShifted.lo = N3.frac (33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e3b4e0f387cec73
  have hBridge21 : q11EdgeS004G038082F04AtanShifted.hi = N3.frac (33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82a6bbc29206c490
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G038082F04AtanSeries.lo) = q11EdgeS004G038082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G038082F04AtanSeries.hi) = q11EdgeS004G038082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c8a8fa74a251c942 : q11EdgeS004G038082F04AtanPositive.lo = N3.frac (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b88e40f50bb9372f : q11EdgeS004G038082F04AtanPositive.hi = N3.frac (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F04AtanPositive_exact : atanP q11EdgeS004G038082F04AtanMagnitude = q11EdgeS004G038082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082F04AtanMagnitude q11EdgeS004G038082F04AtanReduced q11EdgeS004G038082F04AtanShifted q11EdgeS004G038082F04AtanPositive
    q11EdgeS004G038082F04AtanReduced_exact q11EdgeS004G038082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F04AtanMagnitude = N3.frac (1739704417426807075981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (1 : Int) * 293977863770000000000 < (1739704417426807075981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1445726553656807075980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082F04AtanShifted.lo = N3.frac (33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e3b4e0f387cec73
  have hBridge24 : q11EdgeS004G038082F04AtanShifted.hi = N3.frac (33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82a6bbc29206c490
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (33478630378458927358734334797726490011135557541847240772651574528950452704499251941939822392148807856459275648351565322021332257110539706142086742544330427519761257195061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F04AtanShifted.hi) = N3.frac (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (33478630378276919532612641548427226390034576055596468072392270674232169215174796442003959538814269790876152710245503415183885504533972902428878905015505746579956343118283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F04AtanShifted.lo) = N3.frac (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082F04AtanPositive.lo = N3.frac (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8a8fa74a251c942
  have hBridge46 : q11EdgeS004G038082F04AtanPositive.hi = N3.frac (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b88e40f50bb9372f
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F04AtanShifted.hi) = q11EdgeS004G038082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F04AtanShifted.lo) = q11EdgeS004G038082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082F04AtanValue_exact : atanI q11EdgeS004G038082F04AtanArgument = q11EdgeS004G038082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082F04AtanArgument q11EdgeS004G038082F04AtanMagnitude q11EdgeS004G038082F04AtanPositive q11EdgeS004G038082F04AtanValue
    q11EdgeS004G038082F04AtanMagnitude_exact q11EdgeS004G038082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F04AtanArgument = N3.frac (1739704417426807075981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (1739704417426807075981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1739704417426807075981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F04AtanPositive.lo = N3.frac (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8a8fa74a251c942
  have hBridge10 : q11EdgeS004G038082F04AtanPositive.hi = N3.frac (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b88e40f50bb9372f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1543050470038 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76025024827835679582568729456306296221151010083031399902285057196065714118283046740641260816341104746631810851109606568152236496478427107531483287203972440225656428560384 rfl
  have hInt13 : (280667596000399809213164653752965220830463737351977717966060750865372154095965993997304507410638292722515833211211329296172965912644941188594021275828810633454155297331659 : Int) * 1099511627776 < ((1543050470038 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123966674299608046728661915473163109990327181328657311906355974265374100957466417946746029370318444893751341664252187321021742617439497602330690548060027559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G038082F04AtanPositive.lo) = N3.frac (1543050470038) 1099511627776 := root129_rdn_cert (1543050470038 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1543050470040 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76153047966892064120240451873218377209375611349105564354487117359000352005046607775172461907964451465107045580779133068623920030100590507622893385210571359772639003410431 rfl
  have hInt17 : (280667596000581817040286305497901703083120872062875837697377445677148881144333654654547569339351578111535892600250688951212328427798316961753099008927224937943271080584757 : Int) * 1099511627776 ≤ (1543050470040 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123838651160551662190990193056251029002102580062583147454153914102439463070702856912214828278695098175276106934582660820550059083817334202239280450053428640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G038082F04AtanPositive.hi) = N3.frac (1543050470040) 1099511627776 := root129_rup_cert (1543050470040 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082F04AtanValue.lo = N3.frac (771525235019) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G038082F04AtanValue.hi = N3.frac (192881308755) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1543050470038 : Int) * 549755813888 = (771525235019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082F04AtanPositive.lo) = q11EdgeS004G038082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1543050470040 : Int) * 137438953472 = (192881308755 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082F04AtanPositive.hi) = q11EdgeS004G038082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082F04 : EV := ⟨⟨((3621667086249 : Rat) / 549755813888), ((1810833543127 : Rat) / 274877906944)⟩, ⟨((2014550049189 : Rat) / 1099511627776), ((1007275024595 : Rat) / 549755813888)⟩, ⟨((771525235019 : Rat) / 549755813888), ((192881308755 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G038082F04AtU_exact : edge q11EdgeS004G038082F04U q11EdgeS004G038082Y = q11EdgeS004G038082F04 := by
  refine q11Edge082_exact q11EdgeS004G038082F04U q11EdgeS004G038082Y q11EdgeS004G038082F04LogArgument q11EdgeS004G038082F04AtanArgument q11EdgeS004G038082F04LogValue q11EdgeS004G038082F04AtanValue q11EdgeS004G038082F04
    q11EdgeS004G038082F04LogArgument_exact q11EdgeS004G038082F04AtanArgument_exact q11EdgeS004G038082F04LogValue_exact q11EdgeS004G038082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F04U = N3.frac (1739704417426807075981) (282400206314498845000) := rfl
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
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (1739704417426807075981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1739704417426807075981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082F04LogValue.lo = N3.frac (2014550049189) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G038082F04LogValue.hi = N3.frac (1007275024595) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2014550049189 : Int) * (1099511627776 : Int) = (2014550049189 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.lo) = N3.frac (2014550049189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1007275024595 : Int) * (549755813888 : Int) = (1007275024595 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.hi) = N3.frac (1007275024595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082F04AtanValue.lo = N3.frac (771525235019) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G038082F04AtanValue.hi = N3.frac (192881308755) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2014550049189 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (915038421413 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.lo) - (1 : Rat)) = N3.frac (915038421413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1739704417426807075981 : Int) * (915038421413 : Int) * (310502310529132858855621918720000 : Int) = (1591896383847448354274552588381153 : Int) * 282400206314498845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.lo) - (1 : Rat))) = N3.frac (1591896383847448354274552588381153) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (771525235019 : Int) * (242579930100885045980954624 : Int) = (354392719430520024002546875 : Int) * 56480041262899769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082F04AtanValue.lo) = N3.frac (354392719430520024002546875) (242579930100885045980954624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1591896383847448354274552588381153 : Int) * 242579930100885045980954624 + (354392719430520024002546875 : Int) * 310502310529132858855621918720000) * (310502310529132858855621918720000 : Int) = (2045519064718513984997812588381153 : Int) * 310502310529132858855621918720000 * 242579930100885045980954624 := rfl
  have hBridge57 : ((q11EdgeS004G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F04AtanValue.lo)) = N3.frac (2045519064718513984997812588381153) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1007275024595 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (457519210707 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.hi) - (1 : Rat)) = N3.frac (457519210707) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1739704417426807075981 : Int) * (457519210707 : Int) * (155251155264566429427810959360000 : Int) = (795948191924594029345989697728567 : Int) * 282400206314498845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.hi) - (1 : Rat))) = N3.frac (795948191924594029345989697728567) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (60644982525221261495238656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (192881308755 : Int) * (60644982525221261495238656 : Int) = (88598179857744841103671875 : Int) * 56480041262899769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082F04AtanValue.hi) = N3.frac (88598179857744841103671875) (60644982525221261495238656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (60644982525221261495238656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((795948191924594029345989697728567 : Int) * 60644982525221261495238656 + (88598179857744841103671875 : Int) * 155251155264566429427810959360000) * (155251155264566429427810959360000 : Int) = (1022759532360420822571389697728567 : Int) * 155251155264566429427810959360000 * 60644982525221261495238656 := rfl
  have hBridge77 : ((q11EdgeS004G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F04AtanValue.hi)) = N3.frac (1022759532360420822571389697728567) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (310502310529132858855621918720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7243334172498 : Int) * 310502310529132858855621918720000 ≤ (2045519064718513984997812588381153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240814168278140963463184387145728 rfl
  have hInt80 : (2045519064718513984997812588381153 : Int) * 1099511627776 < ((7243334172498 : Int)+1) * 310502310529132858855621918720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69688142250991895392437531574271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F04AtanValue.lo))) = N3.frac (7243334172498) 1099511627776 := root129_rdn_cert (7243334172498 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (155251155264566429427810959360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7243334172508 : Int)-1) * 155251155264566429427810959360000 < (1022759532360420822571389697728567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2791384208859707681905670356991 rfl
  have hInt84 : (1022759532360420822571389697728567 : Int) * 1099511627776 ≤ (7243334172508 : Int) * 155251155264566429427810959360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152459771055706721745905289003008 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F04AtanValue.hi))) = N3.frac (7243334172508) 1099511627776 := root129_rup_cert (7243334172508 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082F04.g.lo = N3.frac (3621667086249) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7243334172498 : Int) * 549755813888 = (3621667086249 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F04AtanValue.lo))) = q11EdgeS004G038082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082F04.g.hi = N3.frac (1810833543127) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7243334172508 : Int) * 274877906944 = (1810833543127 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F04AtanValue.hi))) = q11EdgeS004G038082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082F04.l.lo = N3.frac (2014550049189) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2014550049189 : Int) * 1099511627776 = (2014550049189 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.lo) = q11EdgeS004G038082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082F04.l.hi = N3.frac (1007275024595) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1007275024595 : Int) * 549755813888 = (1007275024595 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F04LogValue.hi) = q11EdgeS004G038082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082F04.a.lo = N3.frac (771525235019) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (771525235019 : Int) * 549755813888 = (771525235019 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G038082F04AtanValue.lo = q11EdgeS004G038082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082F04.a.hi = N3.frac (192881308755) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (192881308755 : Int) * 137438953472 = (192881308755 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G038082F04AtanValue.hi = q11EdgeS004G038082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082F04_exact : edge (q11EdgeS004G038082X + frequencyEdge 4) q11EdgeS004G038082Y = q11EdgeS004G038082F04 := by
  rw [q11EdgeS004G038082F04U_exact]
  exact q11EdgeS004G038082F04AtU_exact

end Li2Lean.P0.Q11Data
end
