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
def q11EdgeS004G038082P06U : Rat := ((186503282697063428481 : Rat) / 282400206314498845000)
def q11EdgeS004G038082P06LogArgument : Rat := ((121206458843553437446554972609686201967361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082P06AtanArgument : Rat := ((186503282697063428481 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082P06U_exact : q11EdgeS004G038082X - pinnedEdge 6 = q11EdgeS004G038082P06U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (32 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (186503282697063428481 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 6) = N3.frac (186503282697063428481) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P06U = N3.frac (186503282697063428481) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (186503282697063428481 : Int) * 282400206314498845000 = (186503282697063428481 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 6) = q11EdgeS004G038082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P06LogArgument_exact : q11EdgeS004G038082P06U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P06LogArgument := by
  have hBridge1 : q11EdgeS004G038082P06U = N3.frac (186503282697063428481) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186503282697063428481 : Int) * (186503282697063428481 : Int) * (79749876526471513328433663506334025000000 : Int) = (34783474456780758833654972609686201967361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082P06U * q11EdgeS004G038082P06U) = N3.frac (34783474456780758833654972609686201967361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06U ^ 2) = (q11EdgeS004G038082P06U * q11EdgeS004G038082P06U) := pow_two q11EdgeS004G038082P06U
  have hBridge8 : (q11EdgeS004G038082P06U ^ 2) = N3.frac (34783474456780758833654972609686201967361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((34783474456780758833654972609686201967361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (121206458843553437446554972609686201967361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P06U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (121206458843553437446554972609686201967361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P06LogArgument = N3.frac (121206458843553437446554972609686201967361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121206458843553437446554972609686201967361 : Int) * 79749876526471513328433663506334025000000 = (121206458843553437446554972609686201967361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082P06U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P06AtanArgument_exact : q11EdgeS004G038082P06U / q11EdgeS004G038082Y = q11EdgeS004G038082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P06U = N3.frac (186503282697063428481) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186503282697063428481 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (186503282697063428481 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P06U / q11EdgeS004G038082Y) = N3.frac (186503282697063428481) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P06AtanArgument = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (186503282697063428481 : Int) * 293977863770000000000 = (186503282697063428481 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P06U / q11EdgeS004G038082Y) = q11EdgeS004G038082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P06LogK : Int := 1
def q11EdgeS004G038082P06LogDown : Rat := ((835536784911 : Rat) / 1099511627776)
def q11EdgeS004G038082P06LogUp : Rat := ((52221049057 : Rat) / 68719476736)
def q11EdgeS004G038082P06LogY : Rat := ((-263974842865 : Rat) / 1935048412687)
theorem q11EdgeS004G038082P06LogK_exact : logRed q11EdgeS004G038082P06LogArgument = q11EdgeS004G038082P06LogK := by
  have hBridge1 : q11EdgeS004G038082P06LogArgument = N3.frac (121206458843553437446554972609686201967361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11929717621134686186338933938052279706241 : Int) * 121206458843553437446554972609686201967361 + (-18131173248667237326070826063260917706934 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P06LogArgument.num = (121206458843553437446554972609686201967361 : Int) ∧ q11EdgeS004G038082P06LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (11929717621134686186338933938052279706241) (-18131173248667237326070826063260917706934) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 121206458843553437446554972609686201967361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (121206458843553437446554972609686201967361 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 121206458843553437446554972609686201967361 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 79749876526471513328433663506334025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (79749876526471513328433663506334025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 79749876526471513328433663506334025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121206458843553437446554972609686201967361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (121206458843553437446554972609686201967361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P06LogArgument / pow2z (1 : Int)) = N3.frac (121206458843553437446554972609686201967361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (159499753052943026656867327012668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159499753052943026656867327012668049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (121206458843553437446554972609686201967361 : Int) * 3 ≤ (4 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274379635681111794287804390221613594097917 rfl
  have hBridge42 : (q11EdgeS004G038082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (159499753052943026656867327012668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159499753052943026656867327012668049999999 rfl
  have hInt45 : (2 : Int) * 159499753052943026656867327012668050000000 ≤ (121206458843553437446554972609686201967361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44619870424774259025930263803722505902083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 121206458843553437446554972609686201967361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G038082P06LogDown_exact : rdn (q11EdgeS004G038082P06LogArgument / pow2z q11EdgeS004G038082P06LogK) = q11EdgeS004G038082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogArgument = N3.frac (121206458843553437446554972609686201967361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121206458843553437446554972609686201967361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (121206458843553437446554972609686201967361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P06LogArgument / pow2z q11EdgeS004G038082P06LogK) = N3.frac (121206458843553437446554972609686201967361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159499753052943026656867327012668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (835536784911 : Int) * 159499753052943026656867327012668050000000 ≤ (121206458843553437446554972609686201967361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85717271565555726296045964608393183019136 rfl
  have hInt18 : (121206458843553437446554972609686201967361 : Int) * 1099511627776 < ((835536784911 : Int)+1) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73782481487387300360821362404274866980863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P06LogArgument / pow2z q11EdgeS004G038082P06LogK)) = N3.frac (835536784911) 1099511627776 := root129_rdn_cert (835536784911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P06LogDown = N3.frac (835536784911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (835536784911 : Int) * 1099511627776 = (835536784911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P06LogArgument / pow2z q11EdgeS004G038082P06LogK)) = q11EdgeS004G038082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P06LogUp_exact : rup (q11EdgeS004G038082P06LogArgument / pow2z q11EdgeS004G038082P06LogK) = q11EdgeS004G038082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogArgument = N3.frac (121206458843553437446554972609686201967361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121206458843553437446554972609686201967361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (121206458843553437446554972609686201967361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P06LogArgument / pow2z q11EdgeS004G038082P06LogK) = N3.frac (121206458843553437446554972609686201967361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159499753052943026656867327012668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((835536784912 : Int)-1) * 159499753052943026656867327012668050000000 < (121206458843553437446554972609686201967361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85717271565555726296045964608393183019135 rfl
  have hInt18 : (121206458843553437446554972609686201967361 : Int) * 1099511627776 ≤ (835536784912 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73782481487387300360821362404274866980864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P06LogArgument / pow2z q11EdgeS004G038082P06LogK)) = N3.frac (835536784912) 1099511627776 := root129_rup_cert (835536784912 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P06LogUp = N3.frac (52221049057) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (835536784912 : Int) * 68719476736 = (52221049057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P06LogArgument / pow2z q11EdgeS004G038082P06LogK)) = q11EdgeS004G038082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P06LogY_exact : logCoordinate q11EdgeS004G038082P06LogDown = q11EdgeS004G038082P06LogY := by
  have hBridge1 : q11EdgeS004G038082P06LogDown = N3.frac (835536784911) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((835536784911 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-263974842865 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P06LogDown - (1 : Rat)) = N3.frac (-263974842865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((835536784911 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1935048412687 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P06LogDown + (1 : Rat)) = N3.frac (1935048412687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-263974842865 : Int) * 1099511627776 * (1935048412687 : Int) = (-263974842865 : Int) * 1099511627776 * (1935048412687 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P06LogDown - (1 : Rat)) / (q11EdgeS004G038082P06LogDown + (1 : Rat))) = N3.frac (-263974842865) (1935048412687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P06LogDown = ((q11EdgeS004G038082P06LogDown - (1 : Rat)) / (q11EdgeS004G038082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P06LogDown = N3.frac (-263974842865) (1935048412687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt23 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-263974842865 : Int) * 1935048412687 = (-263974842865 : Int) * 1935048412687 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P06LogDown = q11EdgeS004G038082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P06LogH0 : Rat := ((513295674117912748183987024409615325471796777669727477557585857845459620713525845535801244487633974248435946284160007705934332 : Rat) / 510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357)
def q11EdgeS004G038082P06LogH1 : Rat := ((45923369295023700972481140539153022400960011158025587836358894958277373633205452005668695323467659591 : Rat) / 136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053)
def q11EdgeS004G038082P06LogH2 : Rat := ((36872524395837981005323731695059976182026443159780457977539345248495465423712 : Rat) / 181909026281895462174069572506720805143179587254032828292322187470445959974185)
def q11EdgeS004G038082P06LogH3 : Rat := ((1408438579602442387308530743325031553651073129371439 : Rat) / 9716292374859091812505575734424818788822215647705973)
def q11EdgeS004G038082P06LogH4 : Rat := ((41815680412857673860833684 : Rat) / 370696823584805347993436931)
def q11EdgeS004G038082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P06LogP1 : Rat := ((69682717665601441408225 : Rat) / 3744412359442478262559969)
def q11EdgeS004G038082P06LogP2 : Rat := ((4855681141263923195908127099356777671097650625 : Rat) / 14020623917545587031032576817351830864101321280961)
def q11EdgeS004G038082P06LogP3 : Rat := ((338357058040879349014203853066748968079633244000888997498389051390625 : Rat) / 52498997483952514335950814576254200618522247403761278006442189746160450209)
def q11EdgeS004G038082P06LogP4 : Rat := ((23577639345626115651156737703293836773038867062746383213898555272187437116127924394562890625 : Rat) / 196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521)
def q11EdgeS004G038082P06LogP5 : Rat := ((1642953985742640538180847122532653389564728055014563846912865085139427055998281383964069580215262626095826650390625 : Rat) / 736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849)
def q11EdgeS004G038082P06LogP6 : Rat := ((114485498726078996532473553047684006461443680483250069568742584136978329598666077933022991351306367439188501866429869452297047246337890625 : Rat) / 2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681)
theorem q11EdgeS004G038082P06LogH6_exact : hsum (q11EdgeS004G038082P06LogY ^ 2) 6 0 = q11EdgeS004G038082P06LogH6 := by
  have hBridge1 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt2 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge6 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge8 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P06LogH5_exact : hsum (q11EdgeS004G038082P06LogY ^ 2) 5 1 = q11EdgeS004G038082P06LogH5 := by
  have hBridge1 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt2 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge6 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge8 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69682717665601441408225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3744412359442478262559969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH6)) = q11EdgeS004G038082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 5 0 q11EdgeS004G038082P06LogH6 q11EdgeS004G038082P06LogH5 q11EdgeS004G038082P06LogH6_exact hBridge32
theorem q11EdgeS004G038082P06LogH4_exact : hsum (q11EdgeS004G038082P06LogY ^ 2) 4 2 = q11EdgeS004G038082P06LogH4 := by
  have hBridge1 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt2 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge6 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge8 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogH4 = N3.frac (41815680412857673860833684) (370696823584805347993436931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41188535953867260888159659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69682717665601441408225 : Int) * (1 : Int) * (41188535953867260888159659 : Int) = (69682717665601441408225 : Int) * 3744412359442478262559969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH5) = N3.frac (69682717665601441408225) (41188535953867260888159659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41188535953867260888159659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (370696823584805347993436931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41188535953867260888159659 + (69682717665601441408225 : Int) * 9) * (370696823584805347993436931 : Int) = (41815680412857673860833684 : Int) * 9 * 41188535953867260888159659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH5)) = N3.frac (41815680412857673860833684) (370696823584805347993436931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (370696823584805347993436931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (370696823584805347993436931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41815680412857673860833684 : Int) * 370696823584805347993436931 = (41815680412857673860833684 : Int) * 370696823584805347993436931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH5)) = q11EdgeS004G038082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 4 1 q11EdgeS004G038082P06LogH5 q11EdgeS004G038082P06LogH4 q11EdgeS004G038082P06LogH5_exact hBridge32
theorem q11EdgeS004G038082P06LogH3_exact : hsum (q11EdgeS004G038082P06LogY ^ 2) 3 3 = q11EdgeS004G038082P06LogH3 := by
  have hBridge1 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt2 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge6 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge8 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogH3 = N3.frac (1408438579602442387308530743325031553651073129371439) (9716292374859091812505575734424818788822215647705973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P06LogH4 = N3.frac (41815680412857673860833684) (370696823584805347993436931) := rfl
  have hInt19 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (370696823584805347993436931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1388041767837013116072225104917831255546030806815139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69682717665601441408225 : Int) * (41815680412857673860833684 : Int) * (1388041767837013116072225104917831255546030806815139 : Int) = (2913830252204181605186519772457185443577474650900 : Int) * 3744412359442478262559969 * 370696823584805347993436931 := rfl
  have hBridge23 : ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH4) = N3.frac (2913830252204181605186519772457185443577474650900) (1388041767837013116072225104917831255546030806815139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1388041767837013116072225104917831255546030806815139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9716292374859091812505575734424818788822215647705973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1388041767837013116072225104917831255546030806815139 + (2913830252204181605186519772457185443577474650900 : Int) * 7) * (9716292374859091812505575734424818788822215647705973 : Int) = (1408438579602442387308530743325031553651073129371439 : Int) * 7 * 1388041767837013116072225104917831255546030806815139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH4)) = N3.frac (1408438579602442387308530743325031553651073129371439) (9716292374859091812505575734424818788822215647705973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9716292374859091812505575734424818788822215647705973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9716292374859091812505575734424818788822215647705973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1408438579602442387308530743325031553651073129371439 : Int) * 9716292374859091812505575734424818788822215647705973 = (1408438579602442387308530743325031553651073129371439 : Int) * 9716292374859091812505575734424818788822215647705973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH4)) = q11EdgeS004G038082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 3 2 q11EdgeS004G038082P06LogH4 q11EdgeS004G038082P06LogH3 q11EdgeS004G038082P06LogH4_exact hBridge32
theorem q11EdgeS004G038082P06LogH2_exact : hsum (q11EdgeS004G038082P06LogY ^ 2) 2 4 = q11EdgeS004G038082P06LogH2 := by
  have hBridge1 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt2 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge6 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge8 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogH2 = N3.frac (36872524395837981005323731695059976182026443159780457977539345248495465423712) (181909026281895462174069572506720805143179587254032828292322187470445959974185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P06LogH3 = N3.frac (1408438579602442387308530743325031553651073129371439) (9716292374859091812505575734424818788822215647705973) := rfl
  have hInt19 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9716292374859091812505575734424818788822215647705973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36381805256379092434813914501344161028635917450806565658464437494089191994837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69682717665601441408225 : Int) * (1408438579602442387308530743325031553651073129371439 : Int) * (36381805256379092434813914501344161028635917450806565658464437494089191994837 : Int) = (98143827891777714101963438743163030678105141794778463814981550881254685775 : Int) * 3744412359442478262559969 * 9716292374859091812505575734424818788822215647705973 := rfl
  have hBridge23 : ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH3) = N3.frac (98143827891777714101963438743163030678105141794778463814981550881254685775) (36381805256379092434813914501344161028635917450806565658464437494089191994837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36381805256379092434813914501344161028635917450806565658464437494089191994837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181909026281895462174069572506720805143179587254032828292322187470445959974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36381805256379092434813914501344161028635917450806565658464437494089191994837 + (98143827891777714101963438743163030678105141794778463814981550881254685775 : Int) * 5) * (181909026281895462174069572506720805143179587254032828292322187470445959974185 : Int) = (36872524395837981005323731695059976182026443159780457977539345248495465423712 : Int) * 5 * 36381805256379092434813914501344161028635917450806565658464437494089191994837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH3)) = N3.frac (36872524395837981005323731695059976182026443159780457977539345248495465423712) (181909026281895462174069572506720805143179587254032828292322187470445959974185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181909026281895462174069572506720805143179587254032828292322187470445959974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181909026281895462174069572506720805143179587254032828292322187470445959974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36872524395837981005323731695059976182026443159780457977539345248495465423712 : Int) * 181909026281895462174069572506720805143179587254032828292322187470445959974185 = (36872524395837981005323731695059976182026443159780457977539345248495465423712 : Int) * 181909026281895462174069572506720805143179587254032828292322187470445959974185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH3)) = q11EdgeS004G038082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 2 3 q11EdgeS004G038082P06LogH3 q11EdgeS004G038082P06LogH2 q11EdgeS004G038082P06LogH3_exact hBridge32
theorem q11EdgeS004G038082P06LogH1_exact : hsum (q11EdgeS004G038082P06LogY ^ 2) 1 5 = q11EdgeS004G038082P06LogH1 := by
  have hBridge1 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt2 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge6 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge8 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogH1 = N3.frac (45923369295023700972481140539153022400960011158025587836358894958277373633205452005668695323467659591) (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P06LogH2 = N3.frac (36872524395837981005323731695059976182026443159780457977539345248495465423712) (181909026281895462174069572506720805143179587254032828292322187470445959974185) := rfl
  have hInt19 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181909026281895462174069572506720805143179587254032828292322187470445959974185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69682717665601441408225 : Int) * (36872524395837981005323731695059976182026443159780457977539345248495465423712 : Int) * (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 : Int) = (513875541418635878895009984051171780389292444923581015908295476741543096475978493511888828317366240 : Int) * 3744412359442478262559969 * 181909026281895462174069572506720805143179587254032828292322187470445959974185 := rfl
  have hBridge23 : ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH2) = N3.frac (513875541418635878895009984051171780389292444923581015908295476741543096475978493511888828317366240) (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 + (513875541418635878895009984051171780389292444923581015908295476741543096475978493511888828317366240 : Int) * 3) * (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 : Int) = (45923369295023700972481140539153022400960011158025587836358894958277373633205452005668695323467659591 : Int) * 3 * 136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH2)) = N3.frac (45923369295023700972481140539153022400960011158025587836358894958277373633205452005668695323467659591) (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45923369295023700972481140539153022400960011158025587836358894958277373633205452005668695323467659591 : Int) * 136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 = (45923369295023700972481140539153022400960011158025587836358894958277373633205452005668695323467659591 : Int) * 136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH2)) = q11EdgeS004G038082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 1 4 q11EdgeS004G038082P06LogH2 q11EdgeS004G038082P06LogH1 q11EdgeS004G038082P06LogH2_exact hBridge32
theorem q11EdgeS004G038082P06LogH0_exact : hsum (q11EdgeS004G038082P06LogY ^ 2) 0 6 = q11EdgeS004G038082P06LogH0 := by
  have hBridge1 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt2 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge6 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge8 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P06LogH0 = N3.frac (513295674117912748183987024409615325471796777669727477557585857845459620713525845535801244487633974248435946284160007705934332) (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P06LogH1 = N3.frac (45923369295023700972481140539153022400960011158025587836358894958277373633205452005668695323467659591) (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053) := rfl
  have hInt19 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69682717665601441408225 : Int) * (45923369295023700972481140539153022400960011158025587836358894958277373633205452005668695323467659591 : Int) * (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 : Int) = (3200065176838286860248025030924626297335639212021545095749449721547917306280581977267829247429139802836127236089655967535975 : Int) * 3744412359442478262559969 * 136228481260815195280758391665305551861712156139306020461351798444607491610188420536470419485450880053 := rfl
  have hBridge23 : ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH1) = N3.frac (3200065176838286860248025030924626297335639212021545095749449721547917306280581977267829247429139802836127236089655967535975) (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 + (3200065176838286860248025030924626297335639212021545095749449721547917306280581977267829247429139802836127236089655967535975 : Int) * 1) * (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 : Int) = (513295674117912748183987024409615325471796777669727477557585857845459620713525845535801244487633974248435946284160007705934332 : Int) * 1 * 510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH1)) = N3.frac (513295674117912748183987024409615325471796777669727477557585857845459620713525845535801244487633974248435946284160007705934332) (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (513295674117912748183987024409615325471796777669727477557585857845459620713525845535801244487633974248435946284160007705934332 : Int) * 510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 = (513295674117912748183987024409615325471796777669727477557585857845459620713525845535801244487633974248435946284160007705934332 : Int) * 510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P06LogY ^ 2) * q11EdgeS004G038082P06LogH1)) = q11EdgeS004G038082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 0 5 q11EdgeS004G038082P06LogH1 q11EdgeS004G038082P06LogH0 q11EdgeS004G038082P06LogH1_exact hBridge32
theorem q11EdgeS004G038082P06LogP0_exact : (q11EdgeS004G038082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P06LogP0 := by
  have hBridge1 : q11EdgeS004G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P06LogP1_exact : (q11EdgeS004G038082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P06LogP1 := by
  have hBridge1 : q11EdgeS004G038082P06LogP1 = N3.frac (69682717665601441408225) (3744412359442478262559969) := rfl
  have hBridge2 : q11EdgeS004G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt4 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge8 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge10 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (69682717665601441408225 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1 * 3744412359442478262559969 := rfl
  have hBridge15 : (q11EdgeS004G038082P06LogP0 * (q11EdgeS004G038082P06LogY ^ 2)) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69682717665601441408225 : Int) * 3744412359442478262559969 = (69682717665601441408225 : Int) * 3744412359442478262559969 := rfl
  have hBridge19 : (q11EdgeS004G038082P06LogP0 * (q11EdgeS004G038082P06LogY ^ 2)) = q11EdgeS004G038082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 0 q11EdgeS004G038082P06LogP0 q11EdgeS004G038082P06LogP1 q11EdgeS004G038082P06LogP0_exact hBridge19
theorem q11EdgeS004G038082P06LogP2_exact : (q11EdgeS004G038082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P06LogP2 := by
  have hBridge1 : q11EdgeS004G038082P06LogP2 = N3.frac (4855681141263923195908127099356777671097650625) (14020623917545587031032576817351830864101321280961) := rfl
  have hBridge2 : q11EdgeS004G038082P06LogP1 = N3.frac (69682717665601441408225) (3744412359442478262559969) := rfl
  have hBridge3 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt4 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge8 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge10 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge9.trans hBridge8
  have hInt11 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14020623917545587031032576817351830864101321280961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69682717665601441408225 : Int) * (69682717665601441408225 : Int) * (14020623917545587031032576817351830864101321280961 : Int) = (4855681141263923195908127099356777671097650625 : Int) * 3744412359442478262559969 * 3744412359442478262559969 := rfl
  have hBridge15 : (q11EdgeS004G038082P06LogP1 * (q11EdgeS004G038082P06LogY ^ 2)) = N3.frac (4855681141263923195908127099356777671097650625) (14020623917545587031032576817351830864101321280961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14020623917545587031032576817351830864101321280961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14020623917545587031032576817351830864101321280961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4855681141263923195908127099356777671097650625 : Int) * 14020623917545587031032576817351830864101321280961 = (4855681141263923195908127099356777671097650625 : Int) * 14020623917545587031032576817351830864101321280961 := rfl
  have hBridge19 : (q11EdgeS004G038082P06LogP1 * (q11EdgeS004G038082P06LogY ^ 2)) = q11EdgeS004G038082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 1 q11EdgeS004G038082P06LogP1 q11EdgeS004G038082P06LogP2 q11EdgeS004G038082P06LogP1_exact hBridge19
theorem q11EdgeS004G038082P06LogP3_exact : (q11EdgeS004G038082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P06LogP3 := by
  have hBridge1 : q11EdgeS004G038082P06LogP3 = N3.frac (338357058040879349014203853066748968079633244000888997498389051390625) (52498997483952514335950814576254200618522247403761278006442189746160450209) := rfl
  have hBridge2 : q11EdgeS004G038082P06LogP2 = N3.frac (4855681141263923195908127099356777671097650625) (14020623917545587031032576817351830864101321280961) := rfl
  have hBridge3 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt4 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge8 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge10 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge9.trans hBridge8
  have hInt11 : (14020623917545587031032576817351830864101321280961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52498997483952514335950814576254200618522247403761278006442189746160450209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4855681141263923195908127099356777671097650625 : Int) * (69682717665601441408225 : Int) * (52498997483952514335950814576254200618522247403761278006442189746160450209 : Int) = (338357058040879349014203853066748968079633244000888997498389051390625 : Int) * 14020623917545587031032576817351830864101321280961 * 3744412359442478262559969 := rfl
  have hBridge15 : (q11EdgeS004G038082P06LogP2 * (q11EdgeS004G038082P06LogY ^ 2)) = N3.frac (338357058040879349014203853066748968079633244000888997498389051390625) (52498997483952514335950814576254200618522247403761278006442189746160450209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52498997483952514335950814576254200618522247403761278006442189746160450209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52498997483952514335950814576254200618522247403761278006442189746160450209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (338357058040879349014203853066748968079633244000888997498389051390625 : Int) * 52498997483952514335950814576254200618522247403761278006442189746160450209 = (338357058040879349014203853066748968079633244000888997498389051390625 : Int) * 52498997483952514335950814576254200618522247403761278006442189746160450209 := rfl
  have hBridge19 : (q11EdgeS004G038082P06LogP2 * (q11EdgeS004G038082P06LogY ^ 2)) = q11EdgeS004G038082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 2 q11EdgeS004G038082P06LogP2 q11EdgeS004G038082P06LogP3 q11EdgeS004G038082P06LogP2_exact hBridge19
theorem q11EdgeS004G038082P06LogP4_exact : (q11EdgeS004G038082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P06LogP4 := by
  have hBridge1 : q11EdgeS004G038082P06LogP4 = N3.frac (23577639345626115651156737703293836773038867062746383213898555272187437116127924394562890625) (196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521) := rfl
  have hBridge2 : q11EdgeS004G038082P06LogP3 = N3.frac (338357058040879349014203853066748968079633244000888997498389051390625) (52498997483952514335950814576254200618522247403761278006442189746160450209) := rfl
  have hBridge3 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt4 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge8 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge10 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge9.trans hBridge8
  have hInt11 : (52498997483952514335950814576254200618522247403761278006442189746160450209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338357058040879349014203853066748968079633244000888997498389051390625 : Int) * (69682717665601441408225 : Int) * (196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521 : Int) = (23577639345626115651156737703293836773038867062746383213898555272187437116127924394562890625 : Int) * 52498997483952514335950814576254200618522247403761278006442189746160450209 * 3744412359442478262559969 := rfl
  have hBridge15 : (q11EdgeS004G038082P06LogP3 * (q11EdgeS004G038082P06LogY ^ 2)) = N3.frac (23577639345626115651156737703293836773038867062746383213898555272187437116127924394562890625) (196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23577639345626115651156737703293836773038867062746383213898555272187437116127924394562890625 : Int) * 196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521 = (23577639345626115651156737703293836773038867062746383213898555272187437116127924394562890625 : Int) * 196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521 := rfl
  have hBridge19 : (q11EdgeS004G038082P06LogP3 * (q11EdgeS004G038082P06LogY ^ 2)) = q11EdgeS004G038082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 3 q11EdgeS004G038082P06LogP3 q11EdgeS004G038082P06LogP4 q11EdgeS004G038082P06LogP3_exact hBridge19
theorem q11EdgeS004G038082P06LogP5_exact : (q11EdgeS004G038082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P06LogP5 := by
  have hBridge1 : q11EdgeS004G038082P06LogP5 = N3.frac (1642953985742640538180847122532653389564728055014563846912865085139427055998281383964069580215262626095826650390625) (736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849) := rfl
  have hBridge2 : q11EdgeS004G038082P06LogP4 = N3.frac (23577639345626115651156737703293836773038867062746383213898555272187437116127924394562890625) (196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521) := rfl
  have hBridge3 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt4 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge8 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge10 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge9.trans hBridge8
  have hInt11 : (196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23577639345626115651156737703293836773038867062746383213898555272187437116127924394562890625 : Int) * (69682717665601441408225 : Int) * (736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849 : Int) = (1642953985742640538180847122532653389564728055014563846912865085139427055998281383964069580215262626095826650390625 : Int) * 196577895037251364041498400671436582773033414342432929958660603816172426565928456762583577901083521 * 3744412359442478262559969 := rfl
  have hBridge15 : (q11EdgeS004G038082P06LogP4 * (q11EdgeS004G038082P06LogY ^ 2)) = N3.frac (1642953985742640538180847122532653389564728055014563846912865085139427055998281383964069580215262626095826650390625) (736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1642953985742640538180847122532653389564728055014563846912865085139427055998281383964069580215262626095826650390625 : Int) * 736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849 = (1642953985742640538180847122532653389564728055014563846912865085139427055998281383964069580215262626095826650390625 : Int) * 736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849 := rfl
  have hBridge19 : (q11EdgeS004G038082P06LogP4 * (q11EdgeS004G038082P06LogY ^ 2)) = q11EdgeS004G038082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 4 q11EdgeS004G038082P06LogP4 q11EdgeS004G038082P06LogP5 q11EdgeS004G038082P06LogP4_exact hBridge19
theorem q11EdgeS004G038082P06LogP6_exact : (q11EdgeS004G038082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P06LogP6 := by
  have hBridge1 : q11EdgeS004G038082P06LogP6 = N3.frac (114485498726078996532473553047684006461443680483250069568742584136978329598666077933022991351306367439188501866429869452297047246337890625) (2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681) := rfl
  have hBridge2 : q11EdgeS004G038082P06LogP5 = N3.frac (1642953985742640538180847122532653389564728055014563846912865085139427055998281383964069580215262626095826650390625) (736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849) := rfl
  have hBridge3 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hInt4 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge8 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge10 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge9.trans hBridge8
  have hInt11 : (736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1642953985742640538180847122532653389564728055014563846912865085139427055998281383964069580215262626095826650390625 : Int) * (69682717665601441408225 : Int) * (2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681 : Int) = (114485498726078996532473553047684006461443680483250069568742584136978329598666077933022991351306367439188501866429869452297047246337890625 : Int) * 736068699770670218360373736477187156095903518697988358530788467711272299288954204269167987359602935707936246822612340170849 * 3744412359442478262559969 := rfl
  have hBridge15 : (q11EdgeS004G038082P06LogP5 * (q11EdgeS004G038082P06LogY ^ 2)) = N3.frac (114485498726078996532473553047684006461443680483250069568742584136978329598666077933022991351306367439188501866429869452297047246337890625) (2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114485498726078996532473553047684006461443680483250069568742584136978329598666077933022991351306367439188501866429869452297047246337890625 : Int) * 2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681 = (114485498726078996532473553047684006461443680483250069568742584136978329598666077933022991351306367439188501866429869452297047246337890625 : Int) * 2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681 := rfl
  have hBridge19 : (q11EdgeS004G038082P06LogP5 * (q11EdgeS004G038082P06LogY ^ 2)) = q11EdgeS004G038082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06LogY ^ 2) 5 q11EdgeS004G038082P06LogP5 q11EdgeS004G038082P06LogP6 q11EdgeS004G038082P06LogP5_exact hBridge19
def q11EdgeS004G038082P06LogPositive : QI := ⟨((57531969231 : Rat) / 137438953472), ((115063938469 : Rat) / 274877906944)⟩
theorem q11EdgeS004G038082P06LogPositive_exact : logPos q11EdgeS004G038082P06LogArgument q11EdgeS004G038082P06LogK = q11EdgeS004G038082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P06LogArgument q11EdgeS004G038082P06LogK q11EdgeS004G038082P06LogDown q11EdgeS004G038082P06LogUp q11EdgeS004G038082P06LogY q11EdgeS004G038082P06LogH0 q11EdgeS004G038082P06LogP6 q11EdgeS004G038082P06LogPositive
    q11EdgeS004G038082P06LogDown_exact q11EdgeS004G038082P06LogUp_exact q11EdgeS004G038082P06LogY_exact q11EdgeS004G038082P06LogH0_exact q11EdgeS004G038082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P06LogDown = N3.frac (835536784911) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082P06LogUp = N3.frac (52221049057) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G038082P06LogY = N3.frac (-263974842865) (1935048412687) := rfl
  have hBridge7 : q11EdgeS004G038082P06LogH0 = N3.frac (513295674117912748183987024409615325471796777669727477557585857845459620713525845535801244487633974248435946284160007705934332) (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357) := rfl
  have hBridge8 : q11EdgeS004G038082P06LogP6 = N3.frac (114485498726078996532473553047684006461443680483250069568742584136978329598666077933022991351306367439188501866429869452297047246337890625) (2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (835536784911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835536784910 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1935048412687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1935048412686 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-263974842865 : Int) * 1 < (0 : Int) * 1935048412687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263974842864 rfl
  have hBridge16 : q11EdgeS004G038082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082P06LogY) = N3.frac (263974842865) (1935048412687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-263974842865) (1935048412687))
  have hInt18 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-263974842865 : Int) * (513295674117912748183987024409615325471796777669727477557585857845459620713525845535801244487633974248435946284160007705934332 : Int) * (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 : Int) = (-135497144918560265183648288877727124936513386374579651755636540813501430831555484255429395245494625787866335392378718672691204417708741180 : Int) * 1935048412687 * 510095608941074461323738999378690699174461138457705932461836408123911703407245263558533415240204834445599819048070351738398357 := rfl
  have hBridge22 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0) = N3.frac (-135497144918560265183648288877727124936513386374579651755636540813501430831555484255429395245494625787866335392378718672691204417708741180) (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-135497144918560265183648288877727124936513386374579651755636540813501430831555484255429395245494625787866335392378718672691204417708741180 : Int) * (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 : Int) = (-270994289837120530367296577755454249873026772749159303511273081627002861663110968510858790490989251575732670784757437345382408835417482360 : Int) * 1 * 987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) = N3.frac (-270994289837120530367296577755454249873026772749159303511273081627002861663110968510858790490989251575732670784757437345382408835417482360) (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5333273498119271820057708155798453899299130917285986450268764613744949169536881146581403347376802029986525067992627824955291728191376682738163916204736199280847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263974842865 : Int) * (114485498726078996532473553047684006461443680483250069568742584136978329598666077933022991351306367439188501866429869452297047246337890625 : Int) * (5333273498119271820057708155798453899299130917285986450268764613744949169536881146581403347376802029986525067992627824955291728191376682738163916204736199280847 : Int) = (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625 : Int) * 1935048412687 * 2756144736820052430741113745261329800933475221003767307005844809753490438892561006924416904779603837840795701702578993607949049898352458097568143681 := rfl
  have hBridge32 : ((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) = N3.frac (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625) (5333273498119271820057708155798453899299130917285986450268764613744949169536881146581403347376802029986525067992627824955291728191376682738163916204736199280847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1935048412687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-263974842865 : Int) * (-263974842865 : Int) * (3744412359442478262559969 : Int) = (69682717665601441408225 : Int) * 1935048412687 * 1935048412687 := rfl
  have hBridge37 : (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) = N3.frac (69682717665601441408225) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082P06LogY ^ 2) = (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogY) := pow_two q11EdgeS004G038082P06LogY
  have hBridge39 : (q11EdgeS004G038082P06LogY ^ 2) = N3.frac (69682717665601441408225) (3744412359442478262559969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3744412359442478262559969 - (69682717665601441408225 : Int) * 1) * (3744412359442478262559969 : Int) = (3674729641776876821151744 : Int) * 1 * 3744412359442478262559969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2)) = N3.frac (3674729641776876821151744) (3744412359442478262559969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5333273498119271820057708155798453899299130917285986450268764613744949169536881146581403347376802029986525067992627824955291728191376682738163916204736199280847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3744412359442478262559969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5234022412574245359373900834252597083810708267347633268175736610892013991524216136769608516358750674043107478069793858025506126422649952287101053569314609692672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3674729641776876821151744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625 : Int) * 3744412359442478262559969 * (5234022412574245359373900834252597083810708267347633268175736610892013991524216136769608516358750674043107478069793858025506126422649952287101053569314609692672 : Int) = (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625 : Int) * 5333273498119271820057708155798453899299130917285986450268764613744949169536881146581403347376802029986525067992627824955291728191376682738163916204736199280847 * (3674729641776876821151744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))) = N3.frac (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625) (5234022412574245359373900834252597083810708267347633268175736610892013991524216136769608516358750674043107478069793858025506126422649952287101053569314609692672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5234022412574245359373900834252597083810708267347633268175736610892013991524216136769608516358750674043107478069793858025506126422649952287101053569314609692672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625 : Int) * (2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336 : Int) = (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625 : Int) * 1 * 5234022412574245359373900834252597083810708267347633268175736610892013991524216136769608516358750674043107478069793858025506126422649952287101053569314609692672 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2)))) = N3.frac (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625) (2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G038082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G038082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((52221049057 : Int) * 1099511627776 - (835536784911 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G038082P06LogUp - q11EdgeS004G038082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (835536784911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (835536784911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (835536784911 : Int) = (1 : Int) * 1099511627776 * (835536784911 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082P06LogUp - q11EdgeS004G038082P06LogDown) / q11EdgeS004G038082P06LogDown) = N3.frac (1) (835536784911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-270994289837120530367296577755454249873026772749159303511273081627002861663110968510858790490989251575732670784757437345382408835417482360 : Int) * 2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336 - (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625 : Int) * 987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259) * (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) = (-165971791609771294589820564884927039187328180468613993994287559451298065195919316634323333071677250546174750534259659469331423873005856944463557570906975542857015 : Int) * 987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 * 2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) = N3.frac (-165971791609771294589820564884927039187328180468613993994287559451298065195919316634323333071677250546174750534259659469331423873005856944463557570906975542857015) (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-165971791609771294589820564884927039187328180468613993994287559451298065195919316634323333071677250546174750534259659469331423873005856944463557570906975542857015 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616) * (288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 : Int) = (120666593708825837209491116469298751412884981390821418621686162323977022317219183497995816114590449676142883264976894796328207547484186273714598805265815527870038161137713952861 : Int) * 604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) + ((q11EdgeS004G038082P06LogK : Rat) * L2.lo)) = N3.frac (120666593708825837209491116469298751412884981390821418621686162323977022317219183497995816114590449676142883264976894796328207547484186273714598805265815527870038161137713952861) (288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-270994289837120530367296577755454249873026772749159303511273081627002861663110968510858790490989251575732670784757437345382408835417482360 : Int) * 2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336 + (30221291536537860787236586035530627457833240236613204378909141963192896191718056435975588136393352357233737223305584007212576660155525624429931640625 : Int) * 987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259) * (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) = (-165971791595809057899940073201223736438913030583095037004972259028242041608924198593749590998256528827161021745217672872164244061673646527471704732420347124888265 : Int) * 987059698400034821300774723579613116649871247261150795893699767745240853287532276784239050274207419718701551500582961481693511780538755259 * 2617011206287122679686950417126298541905354133673816634087868305446006995762108068384804258179375337021553739034896929012753063211324976143550526784657304846336 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) = N3.frac (-165971791595809057899940073201223736438913030583095037004972259028242041608924198593749590998256528827161021745217672872164244061673646527471704732420347124888265) (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (835536784911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-165971791595809057899940073201223736438913030583095037004972259028242041608924198593749590998256528827161021745217672872164244061673646527471704732420347124888265 : Int) * 835536784911 + (1 : Int) * 604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616) * (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) = (-165971791595085535489473466595101405709571099338151023336347640832668655096726463319166024455181076791888689679082228616884548950079201499496399399838296477905609 : Int) * 604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 * 835536784911 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) + ((q11EdgeS004G038082P06LogUp - q11EdgeS004G038082P06LogDown) / q11EdgeS004G038082P06LogDown)) = N3.frac (-165971791595085535489473466595101405709571099338151023336347640832668655096726463319166024455181076791888689679082228616884548950079201499496399399838296477905609) (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-165971791595085535489473466595101405709571099338151023336347640832668655096726463319166024455181076791888689679082228616884548950079201499496399399838296477905609 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616) * (288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 : Int) = (120666593715828552845244570619726550073527970872184307730878083283215104126104352953388337130004316061642337114205213275531838870651852058344947072187095022365699978539245094819 : Int) * 604529588652325339007685546356174963180136804878651642474297578558027616021046963796889783639435702851978913717061190601945957601816069489160171687255837419503616 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) + ((q11EdgeS004G038082P06LogUp - q11EdgeS004G038082P06LogDown) / q11EdgeS004G038082P06LogDown)) + ((q11EdgeS004G038082P06LogK : Rat) * L2.hi)) = N3.frac (120666593715828552845244570619726550073527970872184307730878083283215104126104352953388337130004316061642337114205213275531838870651852058344947072187095022365699978539245094819) (288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (460255753848 : Int) * 288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 ≤ (120666593708825837209491116469298751412884981390821418621686162323977022317219183497995816114590449676142883264976894796328207547484186273714598805265815527870038161137713952861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251681484680184549067993391413180909162399493378320062060412260890834946227794334525940356936083327749259087832642778779485197364294268780287701827210848347765652413665442267136 rfl
  have hInt115 : (120666593708825837209491116469298751412884981390821418621686162323977022317219183497995816114590449676142883264976894796328207547484186273714598805265815527870038161137713952861 : Int) * 1099511627776 < ((460255753848 : Int)+1) * 288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36580686422494388370821509154910942634769622107182010500039999392648375925796327379772621255023326824171409201936112308021076669164474071522835361917949860234347586334557732863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) + ((q11EdgeS004G038082P06LogK : Rat) * L2.lo))) = N3.frac (460255753848) 1099511627776 := root129_rdn_cert (460255753848 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((460255753876 : Int)-1) * 288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 < (120666593715828552845244570619726550073527970872184307730878083283215104126104352953388337130004316061642337114205213275531838870651852058344947072187095022365699978539245094819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168170132427580315371443148198666902094989594675555720808395907651972455845072665745678561618477678790653000443538199723076705890162677193799750766308853753333640902662154092543 rfl
  have hInt119 : (120666593715828552845244570619726550073527970872184307730878083283215104126104352953388337130004316061642337114205213275531838870651852058344947072187095022365699978539245094819 : Int) * 1099511627776 ≤ (460255753876 : Int) * 288262171102678937438814900568091851797169115485502072560452260283483322153590661905712978191106654573430497034578891087506274033458742851810537189128798208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120092038675098622067371752369424949702179520809946351752056352631510866308517996160034416572628975782777496591040691364429568143296065658010786422819944454666359097337845907456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) + ((q11EdgeS004G038082P06LogUp - q11EdgeS004G038082P06LogDown) / q11EdgeS004G038082P06LogDown)) + ((q11EdgeS004G038082P06LogK : Rat) * L2.hi))) = N3.frac (460255753876) 1099511627776 := root129_rup_cert (460255753876 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082P06LogPositive.lo = N3.frac (57531969231) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G038082P06LogPositive.hi = N3.frac (115063938469) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (460255753848 : Int) * 137438953472 = (57531969231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) + ((q11EdgeS004G038082P06LogK : Rat) * L2.lo))) = q11EdgeS004G038082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (460255753876 : Int) * 274877906944 = (115063938469 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082P06LogY * q11EdgeS004G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P06LogY) * q11EdgeS004G038082P06LogP6) / ((1 : Rat) - (q11EdgeS004G038082P06LogY ^ 2))))) + ((q11EdgeS004G038082P06LogUp - q11EdgeS004G038082P06LogDown) / q11EdgeS004G038082P06LogDown)) + ((q11EdgeS004G038082P06LogK : Rat) * L2.hi))) = q11EdgeS004G038082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082P06LogValue : QI := ⟨((57531969231 : Rat) / 137438953472), ((115063938469 : Rat) / 274877906944)⟩
theorem q11EdgeS004G038082P06LogValue_exact : logI q11EdgeS004G038082P06LogArgument = q11EdgeS004G038082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P06LogArgument q11EdgeS004G038082P06LogK q11EdgeS004G038082P06LogPositive q11EdgeS004G038082P06LogValue q11EdgeS004G038082P06LogK_exact q11EdgeS004G038082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P06LogArgument = N3.frac (121206458843553437446554972609686201967361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (121206458843553437446554972609686201967361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121206458843553437446554972609686201967360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P06LogPositive.lo = N3.frac (57531969231) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G038082P06LogPositive.hi = N3.frac (115063938469) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G038082P06LogValue.lo = N3.frac (57531969231) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G038082P06LogValue.hi = N3.frac (115063938469) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (57531969231 : Int) * 137438953472 = (57531969231 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G038082P06LogPositive.lo = q11EdgeS004G038082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115063938469 : Int) * 274877906944 = (115063938469 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G038082P06LogPositive.hi = q11EdgeS004G038082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P06AtanMagnitude : Rat := ((186503282697063428481 : Rat) / 293977863770000000000)
def q11EdgeS004G038082P06AtanReduced : Rat := ((186503282697063428481 : Rat) / 293977863770000000000)
def q11EdgeS004G038082P06AtanRatio : Rat := ((-135920460521746286076 : Rat) / 1735421303171190285443)
def q11EdgeS004G038082P06AtanDown : Rat := ((-10764398141 : Rat) / 137438953472)
def q11EdgeS004G038082P06AtanUp : Rat := ((-86115185127 : Rat) / 1099511627776)
def q11EdgeS004G038082P06AtanIndex : Nat := 3
theorem q11EdgeS004G038082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P06AtanArgument = q11EdgeS004G038082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P06AtanArgument = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (186503282697063428481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186503282697063428481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P06AtanMagnitude = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (186503282697063428481 : Int) * 293977863770000000000 = (186503282697063428481 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P06AtanArgument = q11EdgeS004G038082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P06AtanMagnitude = q11EdgeS004G038082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P06AtanMagnitude = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (186503282697063428481 : Int) * 1 ≤ (1 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107474581072936571519 rfl
  have hBridge6 : q11EdgeS004G038082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P06AtanReduced = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (186503282697063428481 : Int) * 293977863770000000000 = (186503282697063428481 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P06AtanMagnitude = q11EdgeS004G038082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P06AtanIndex_exact : atIdx q11EdgeS004G038082P06AtanReduced = q11EdgeS004G038082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P06AtanReduced = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt12 : (1 : Int) * 293977863770000000000 ≤ (186503282697063428481 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1198048397806507427848 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt24 : (3 : Int) * 293977863770000000000 ≤ (186503282697063428481 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610092670266507427848 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt36 : (5 : Int) * 293977863770000000000 ≤ (186503282697063428481 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22136942726507427848 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G038082P06AtanIndex]
theorem q11EdgeS004G038082P06AtanRatio_exact : (q11EdgeS004G038082P06AtanReduced - (q11EdgeS004G038082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P06AtanReduced * ((q11EdgeS004G038082P06AtanIndex : Rat) / 4)) = q11EdgeS004G038082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P06AtanReduced = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G038082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((186503282697063428481 : Int) * 4 - (3 : Int) * 293977863770000000000) * (293977863770000000000 : Int) = (-33980115130436571519 : Int) * 293977863770000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082P06AtanReduced - ((q11EdgeS004G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-33980115130436571519) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186503282697063428481 : Int) * (3 : Int) * (1175911455080000000000 : Int) = (559509848091190285443 : Int) * 293977863770000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082P06AtanReduced * ((q11EdgeS004G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (559509848091190285443) (1175911455080000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1175911455080000000000 + (559509848091190285443 : Int) * 1) * (1175911455080000000000 : Int) = (1735421303171190285443 : Int) * 1 * 1175911455080000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P06AtanReduced * ((q11EdgeS004G038082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1735421303171190285443) (1175911455080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1735421303171190285443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1735421303171190285443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-33980115130436571519 : Int) * 1175911455080000000000 * (1735421303171190285443 : Int) = (-135920460521746286076 : Int) * 293977863770000000000 * (1735421303171190285443 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P06AtanReduced - ((q11EdgeS004G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P06AtanReduced * ((q11EdgeS004G038082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-135920460521746286076) (1735421303171190285443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P06AtanRatio = N3.frac (-135920460521746286076) (1735421303171190285443) := rfl
  have hInt35 : (1735421303171190285443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1735421303171190285443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-135920460521746286076 : Int) * 1735421303171190285443 = (-135920460521746286076 : Int) * 1735421303171190285443 := rfl
  have hBridge38 : ((q11EdgeS004G038082P06AtanReduced - ((q11EdgeS004G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P06AtanReduced * ((q11EdgeS004G038082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P06AtanDown_exact : rdn q11EdgeS004G038082P06AtanRatio = q11EdgeS004G038082P06AtanDown := by
  have hBridge1 : q11EdgeS004G038082P06AtanRatio = N3.frac (-135920460521746286076) (1735421303171190285443) := rfl
  have hInt2 : 0 < (1735421303171190285443 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86115185128 : Int) * 1735421303171190285443 ≤ (-135920460521746286076 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1333259657533784844728 rfl
  have hInt4 : (-135920460521746286076 : Int) * 1099511627776 < ((-86115185128 : Int)+1) * 1735421303171190285443 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402161645637405440714 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P06AtanRatio) = N3.frac (-86115185128) 1099511627776 := root129_rdn_cert (-86115185128 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86115185128 : Int) * 137438953472 = (-10764398141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P06AtanRatio) = q11EdgeS004G038082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P06AtanUp_exact : rup q11EdgeS004G038082P06AtanRatio = q11EdgeS004G038082P06AtanUp := by
  have hBridge1 : q11EdgeS004G038082P06AtanRatio = N3.frac (-135920460521746286076) (1735421303171190285443) := rfl
  have hInt2 : 0 < (1735421303171190285443 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86115185127 : Int)-1) * 1735421303171190285443 < (-135920460521746286076 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1333259657533784844727 rfl
  have hInt4 : (-135920460521746286076 : Int) * 1099511627776 ≤ (-86115185127 : Int) * 1735421303171190285443 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402161645637405440715 rfl
  have hBridge5 : (rup q11EdgeS004G038082P06AtanRatio) = N3.frac (-86115185127) 1099511627776 := root129_rup_cert (-86115185127 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P06AtanUp = N3.frac (-86115185127) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86115185127 : Int) * 1099511627776 = (-86115185127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P06AtanRatio) = q11EdgeS004G038082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P06AtanH0 : Rat := ((1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811 : Rat) / (495 * 2 ^ 370))
def q11EdgeS004G038082P06AtanH1 : Rat := ((20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949 : Rat) / (495 * 2 ^ 296))
def q11EdgeS004G038082P06AtanH2 : Rat := ((664348904628543441941985165793991573046892549986049486980081696222811 : Rat) / (495 * 2 ^ 222))
def q11EdgeS004G038082P06AtanH3 : Rat := ((35156691332595962250173667455189175606305584879 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G038082P06AtanH4 : Rat := ((206741274840222711099695 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G038082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P06AtanP1 : Rat := ((115872267337964255881 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G038082P06AtanP2 : Rat := ((13426382338040658102018942707198043086161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G038082P06AtanP3 : Rat := ((1555745363655168708502564183398520226161709691100779133962841 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G038082P06AtanP4 : Rat := ((180267742687250128689689122091975205073433312414987048246192268219630173269717921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G038082P06AtanP5 : Rat := ((20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G038082P06AtanP6 : Rat := ((2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G038082P06AtanH6_exact : hsum (-q11EdgeS004G038082P06AtanDown ^ 2) 6 0 = q11EdgeS004G038082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge8 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (-115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P06AtanH5_exact : hsum (-q11EdgeS004G038082P06AtanDown ^ 2) 5 1 = q11EdgeS004G038082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge8 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (-115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-115872267337964255881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH6)) = q11EdgeS004G038082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P06AtanDown ^ 2) 5 0 q11EdgeS004G038082P06AtanH6 q11EdgeS004G038082P06AtanH5 q11EdgeS004G038082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9132b65903ebe9c9 : q11EdgeS004G038082P06AtanH4 = N3.frac (206741274840222711099695) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanH4_exact : hsum (-q11EdgeS004G038082P06AtanDown ^ 2) 4 2 = q11EdgeS004G038082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge8 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (-115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P06AtanH4 = N3.frac (206741274840222711099695) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9132b65903ebe9c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-115872267337964255881 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-115872267337964255881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH5) = N3.frac (-115872267337964255881) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-115872267337964255881 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206741274840222711099695 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH5)) = N3.frac (206741274840222711099695) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206741274840222711099695 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206741274840222711099695 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH5)) = q11EdgeS004G038082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P06AtanDown ^ 2) 4 1 q11EdgeS004G038082P06AtanH5 q11EdgeS004G038082P06AtanH4 q11EdgeS004G038082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_63cbd4fdbe6b8052 : q11EdgeS004G038082P06AtanH3 = N3.frac (35156691332595962250173667455189175606305584879) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanH3_exact : hsum (-q11EdgeS004G038082P06AtanDown ^ 2) 3 3 = q11EdgeS004G038082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge8 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (-115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P06AtanH3 = N3.frac (35156691332595962250173667455189175606305584879) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_63cbd4fdbe6b8052
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P06AtanH4 = N3.frac (206741274840222711099695) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9132b65903ebe9c9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-115872267337964255881 : Int) * (206741274840222711099695 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-23955580268077829431272898383689859881056295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH4) = N3.frac (-23955580268077829431272898383689859881056295) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-23955580268077829431272898383689859881056295 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35156691332595962250173667455189175606305584879 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH4)) = N3.frac (35156691332595962250173667455189175606305584879) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35156691332595962250173667455189175606305584879 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35156691332595962250173667455189175606305584879 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH4)) = q11EdgeS004G038082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P06AtanDown ^ 2) 3 2 q11EdgeS004G038082P06AtanH4 q11EdgeS004G038082P06AtanH3 q11EdgeS004G038082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2aa43bb95db81ae : q11EdgeS004G038082P06AtanH2 = N3.frac (664348904628543441941985165793991573046892549986049486980081696222811) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanH2_exact : hsum (-q11EdgeS004G038082P06AtanDown ^ 2) 2 4 = q11EdgeS004G038082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge8 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (-115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P06AtanH2 = N3.frac (664348904628543441941985165793991573046892549986049486980081696222811) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c2aa43bb95db81ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P06AtanH3 = N3.frac (35156691332595962250173667455189175606305584879) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_63cbd4fdbe6b8052
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-115872267337964255881 : Int) * (35156691332595962250173667455189175606305584879 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-581955076686978595204691521948857225125354894365936385446531489057 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH3) = N3.frac (-581955076686978595204691521948857225125354894365936385446531489057) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-581955076686978595204691521948857225125354894365936385446531489057 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (664348904628543441941985165793991573046892549986049486980081696222811 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH3)) = N3.frac (664348904628543441941985165793991573046892549986049486980081696222811) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (664348904628543441941985165793991573046892549986049486980081696222811 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (664348904628543441941985165793991573046892549986049486980081696222811 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH3)) = q11EdgeS004G038082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P06AtanDown ^ 2) 2 3 q11EdgeS004G038082P06AtanH3 q11EdgeS004G038082P06AtanH2 q11EdgeS004G038082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce67e50063650e71 : q11EdgeS004G038082P06AtanH1 = N3.frac (20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanH1_exact : hsum (-q11EdgeS004G038082P06AtanDown ^ 2) 1 5 = q11EdgeS004G038082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge8 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (-115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P06AtanH1 = N3.frac (20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ce67e50063650e71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P06AtanH2 = N3.frac (664348904628543441941985165793991573046892549986049486980081696222811) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c2aa43bb95db81ae
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-115872267337964255881 : Int) * (664348904628543441941985165793991573046892549986049486980081696222811 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-76979613882802304723943824709726200677346313597872069005966861784607556015067607993101491 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH2) = N3.frac (-76979613882802304723943824709726200677346313597872069005966861784607556015067607993101491) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-76979613882802304723943824709726200677346313597872069005966861784607556015067607993101491 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH2)) = N3.frac (20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH2)) = q11EdgeS004G038082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P06AtanDown ^ 2) 1 4 q11EdgeS004G038082P06AtanH2 q11EdgeS004G038082P06AtanH1 q11EdgeS004G038082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb8cdf20c57d7947 : q11EdgeS004G038082P06AtanH0 = N3.frac (1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanH0_exact : hsum (-q11EdgeS004G038082P06AtanDown ^ 2) 0 6 = q11EdgeS004G038082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge8 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (-115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P06AtanH0 = N3.frac (1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cb8cdf20c57d7947
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P06AtanH1 = N3.frac (20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ce67e50063650e71
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-115872267337964255881 : Int) * (20929953892066585459919402337011986085165921496082095515679231522182449597794342174523183949 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-2425201212752804864946022130340831794923138657146090976355334269136839672189979150972063560113265682306668054069 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH1) = N3.frac (-2425201212752804864946022130340831794923138657146090976355334269136839672189979150972063560113265682306668054069) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-2425201212752804864946022130340831794923138657146090976355334269136839672189979150972063560113265682306668054069 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH1)) = N3.frac (1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P06AtanDown ^ 2)) * q11EdgeS004G038082P06AtanH1)) = q11EdgeS004G038082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P06AtanDown ^ 2) 0 5 q11EdgeS004G038082P06AtanH1 q11EdgeS004G038082P06AtanH0 q11EdgeS004G038082P06AtanH1_exact hBridge33
theorem q11EdgeS004G038082P06AtanP0_exact : (q11EdgeS004G038082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3859ca09921a5ec : q11EdgeS004G038082P06AtanP1 = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanP1_exact : (q11EdgeS004G038082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P06AtanP1 = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a3859ca09921a5ec
  have hBridge2 : q11EdgeS004G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge10 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (115872267337964255881 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P06AtanP0 * (q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115872267337964255881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (115872267337964255881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P06AtanP0 * (q11EdgeS004G038082P06AtanDown ^ 2)) = q11EdgeS004G038082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06AtanDown ^ 2) 0 q11EdgeS004G038082P06AtanP0 q11EdgeS004G038082P06AtanP1 q11EdgeS004G038082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ce7401aaa42bb26c : q11EdgeS004G038082P06AtanP2 = N3.frac (13426382338040658102018942707198043086161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanP2_exact : (q11EdgeS004G038082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P06AtanP2 = N3.frac (13426382338040658102018942707198043086161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ce7401aaa42bb26c
  have hBridge2 : q11EdgeS004G038082P06AtanP1 = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a3859ca09921a5ec
  have hBridge3 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge10 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115872267337964255881 : Int) * (115872267337964255881 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (13426382338040658102018942707198043086161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P06AtanP1 * (q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (13426382338040658102018942707198043086161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13426382338040658102018942707198043086161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (13426382338040658102018942707198043086161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P06AtanP1 * (q11EdgeS004G038082P06AtanDown ^ 2)) = q11EdgeS004G038082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06AtanDown ^ 2) 1 q11EdgeS004G038082P06AtanP1 q11EdgeS004G038082P06AtanP2 q11EdgeS004G038082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7ff3903d1737807 : q11EdgeS004G038082P06AtanP3 = N3.frac (1555745363655168708502564183398520226161709691100779133962841) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanP3_exact : (q11EdgeS004G038082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P06AtanP3 = N3.frac (1555745363655168708502564183398520226161709691100779133962841) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b7ff3903d1737807
  have hBridge2 : q11EdgeS004G038082P06AtanP2 = N3.frac (13426382338040658102018942707198043086161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ce7401aaa42bb26c
  have hBridge3 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge10 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13426382338040658102018942707198043086161 : Int) * (115872267337964255881 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1555745363655168708502564183398520226161709691100779133962841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P06AtanP2 * (q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (1555745363655168708502564183398520226161709691100779133962841) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1555745363655168708502564183398520226161709691100779133962841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1555745363655168708502564183398520226161709691100779133962841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P06AtanP2 * (q11EdgeS004G038082P06AtanDown ^ 2)) = q11EdgeS004G038082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06AtanDown ^ 2) 2 q11EdgeS004G038082P06AtanP2 q11EdgeS004G038082P06AtanP3 q11EdgeS004G038082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_59d7d5a2036ec840 : q11EdgeS004G038082P06AtanP4 = N3.frac (180267742687250128689689122091975205073433312414987048246192268219630173269717921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanP4_exact : (q11EdgeS004G038082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P06AtanP4 = N3.frac (180267742687250128689689122091975205073433312414987048246192268219630173269717921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_59d7d5a2036ec840
  have hBridge2 : q11EdgeS004G038082P06AtanP3 = N3.frac (1555745363655168708502564183398520226161709691100779133962841) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b7ff3903d1737807
  have hBridge3 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge10 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1555745363655168708502564183398520226161709691100779133962841 : Int) * (115872267337964255881 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (180267742687250128689689122091975205073433312414987048246192268219630173269717921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P06AtanP3 * (q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (180267742687250128689689122091975205073433312414987048246192268219630173269717921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180267742687250128689689122091975205073433312414987048246192268219630173269717921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (180267742687250128689689122091975205073433312414987048246192268219630173269717921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P06AtanP3 * (q11EdgeS004G038082P06AtanDown ^ 2)) = q11EdgeS004G038082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06AtanDown ^ 2) 3 q11EdgeS004G038082P06AtanP3 q11EdgeS004G038082P06AtanP4 q11EdgeS004G038082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79f226b996037c5a : q11EdgeS004G038082P06AtanP5 = N3.frac (20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanP5_exact : (q11EdgeS004G038082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P06AtanP5 = N3.frac (20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_79f226b996037c5a
  have hBridge2 : q11EdgeS004G038082P06AtanP4 = N3.frac (180267742687250128689689122091975205073433312414987048246192268219630173269717921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_59d7d5a2036ec840
  have hBridge3 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge10 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180267742687250128689689122091975205073433312414987048246192268219630173269717921 : Int) * (115872267337964255881 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P06AtanP4 * (q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P06AtanP4 * (q11EdgeS004G038082P06AtanDown ^ 2)) = q11EdgeS004G038082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06AtanDown ^ 2) 4 q11EdgeS004G038082P06AtanP4 q11EdgeS004G038082P06AtanP5 q11EdgeS004G038082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1272aade5003ebab : q11EdgeS004G038082P06AtanP6 = N3.frac (2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanP6_exact : (q11EdgeS004G038082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P06AtanP6 = N3.frac (2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1272aade5003ebab
  have hBridge2 : q11EdgeS004G038082P06AtanP5 = N3.frac (20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_79f226b996037c5a
  have hBridge3 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10764398141 : Int) * (-10764398141 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (115872267337964255881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P06AtanDown ^ 2) = (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanDown) := pow_two q11EdgeS004G038082P06AtanDown
  have hBridge10 : (q11EdgeS004G038082P06AtanDown ^ 2) = N3.frac (115872267337964255881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20888032073068397923960087150769223224683177606989059448132769069257618098867894142912220881535343401 : Int) * (115872267337964255881 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P06AtanP5 * (q11EdgeS004G038082P06AtanDown ^ 2)) = N3.frac (2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P06AtanP5 * (q11EdgeS004G038082P06AtanDown ^ 2)) = q11EdgeS004G038082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P06AtanDown ^ 2) 5 q11EdgeS004G038082P06AtanP5 q11EdgeS004G038082P06AtanP6 q11EdgeS004G038082P06AtanP5_exact hBridge19
def q11EdgeS004G038082P06AtanSeries : QI := ⟨((-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787 : Rat) / (6435 * 2 ^ 481)), ((-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS004G038082P06AtanShifted : QI := ⟨((2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Rat) / (613689422607421875 * 2 ^ 481)), ((2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS004G038082P06AtanPositive : QI := ⟨((2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Rat) / (613689422607421875 * 2 ^ 481)), ((2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS004G038082P06AtanValue : QI := ⟨((621597204579 : Rat) / 1099511627776), ((621597204581 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_350f74a37a72f0b2 : q11EdgeS004G038082P06AtanSeries.lo = N3.frac (-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01f23d28669a31c7 : q11EdgeS004G038082P06AtanSeries.hi = N3.frac (-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanSeries_exact : atser q11EdgeS004G038082P06AtanRatio = q11EdgeS004G038082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P06AtanRatio q11EdgeS004G038082P06AtanDown q11EdgeS004G038082P06AtanUp q11EdgeS004G038082P06AtanH0 q11EdgeS004G038082P06AtanP6 q11EdgeS004G038082P06AtanSeries
    q11EdgeS004G038082P06AtanDown_exact q11EdgeS004G038082P06AtanUp_exact q11EdgeS004G038082P06AtanH0_exact q11EdgeS004G038082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P06AtanDown = N3.frac (-10764398141) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G038082P06AtanUp = N3.frac (-86115185127) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P06AtanH0 = N3.frac (1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cb8cdf20c57d7947
  have hBridge7 : q11EdgeS004G038082P06AtanP6 = N3.frac (2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1272aade5003ebab
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-10764398141 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10764398140 rfl
  have hBridge11 : q11EdgeS004G038082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-10764398141 : Int) * (1188004063143647781687673902770238320641262831733503085087756313381109270977902748671907684741158294510520532580811 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (-12788148728803928797157570801594168128837771553804516416536408881620626061032401599882673300551338411615777725855211860672351 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanH0) = N3.frac (-12788148728803928797157570801594168128837771553804516416536408881620626061032401599882673300551338411615777725855211860672351) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G038082P06AtanDown) = N3.frac (10764398141) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10764398141) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10764398141 : Int) * (2420343636534553129900371840465176763526720129971890754377532610338624029519716881729626748079045681026562252320768791281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (26053542541693723393765294154712097328543422770896699218676599642895961883859969524536711031645954649896405680502456512556013408621 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G038082P06AtanDown) * q11EdgeS004G038082P06AtanP6) = N3.frac (26053542541693723393765294154712097328543422770896699218676599642895961883859969524536711031645954649896405680502456512556013408621) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26053542541693723393765294154712097328543422770896699218676599642895961883859969524536711031645954649896405680502456512556013408621 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (26053542541693723393765294154712097328543422770896699218676599642895961883859969524536711031645954649896405680502456512556013408621 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G038082P06AtanDown) * q11EdgeS004G038082P06AtanP6) / (13 : Rat)) = N3.frac (26053542541693723393765294154712097328543422770896699218676599642895961883859969524536711031645954649896405680502456512556013408621) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-12788148728803928797157570801594168128837771553804516416536408881620626061032401599882673300551338411615777725855211860672351 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (26053542541693723393765294154712097328543422770896699218676599642895961883859969524536711031645954649896405680502456512556013408621 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanH0) - (((-q11EdgeS004G038082P06AtanDown) * q11EdgeS004G038082P06AtanP6) / (13 : Rat))) = N3.frac (-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-12788148728803928797157570801594168128837771553804516416536408881620626061032401599882673300551338411615777725855211860672351 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (26053542541693723393765294154712097328543422770896699218676599642895961883859969524536711031645954649896405680502456512556013408621 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-3140296896612485252550159318641409139221896956290581549857870822890103736708994836641508429364165996332477242423969483533705113696411292882316135997 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanH0) + (((-q11EdgeS004G038082P06AtanDown) * q11EdgeS004G038082P06AtanP6) / (13 : Rat))) = N3.frac (-3140296896612485252550159318641409139221896956290581549857870822890103736708994836641508429364165996332477242423969483533705113696411292882316135997) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-86115185127 : Int) * 137438953472 - (-10764398141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G038082P06AtanUp - q11EdgeS004G038082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-3140296896612485252550159318641409139221896956290581549857870822890103736708994836641508429364165996332477242423969483533705113696411292882316135997 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanH0) + (((-q11EdgeS004G038082P06AtanDown) * q11EdgeS004G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P06AtanUp - q11EdgeS004G038082P06AtanDown)) = N3.frac (-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G038082P06AtanSeries.lo = N3.frac (-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_350f74a37a72f0b2
  have hBridge53 : q11EdgeS004G038082P06AtanSeries.hi = N3.frac (-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01f23d28669a31c7
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanH0) - (((-q11EdgeS004G038082P06AtanDown) * q11EdgeS004G038082P06AtanP6) / (13 : Rat))) = q11EdgeS004G038082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G038082P06AtanDown * q11EdgeS004G038082P06AtanH0) + (((-q11EdgeS004G038082P06AtanDown) * q11EdgeS004G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P06AtanUp - q11EdgeS004G038082P06AtanDown)) = q11EdgeS004G038082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4a63b06b8651edd9 : q11EdgeS004G038082P06AtanShifted.lo = N3.frac (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2e2e59eaf797999 : q11EdgeS004G038082P06AtanShifted.hi = N3.frac (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanShifted_exact : atanS q11EdgeS004G038082P06AtanReduced = q11EdgeS004G038082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P06AtanReduced q11EdgeS004G038082P06AtanRatio q11EdgeS004G038082P06AtanIndex q11EdgeS004G038082P06AtanSeries q11EdgeS004G038082P06AtanShifted
    q11EdgeS004G038082P06AtanIndex_exact q11EdgeS004G038082P06AtanRatio_exact q11EdgeS004G038082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P06AtanSeries.lo = N3.frac (-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_350f74a37a72f0b2
  have hBridge9 : q11EdgeS004G038082P06AtanSeries.hi = N3.frac (-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01f23d28669a31c7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (-3140296896612511045557275595427568966863110121266936807846414010622330226542641303643773450733995287676398571919072880975328811128358723335590670787 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G038082P06AtanSeries.lo) = N3.frac (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (-3140296896575944571371704394104808368098777353333037158013941981343921006773624416180495025953196938431359519420973336451390091391705861933252578877 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G038082P06AtanSeries.hi) = N3.frac (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P06AtanShifted.lo = N3.frac (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a63b06b8651edd9
  have hBridge21 : q11EdgeS004G038082P06AtanShifted.hi = N3.frac (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b2e2e59eaf797999
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G038082P06AtanSeries.lo) = q11EdgeS004G038082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G038082P06AtanSeries.hi) = q11EdgeS004G038082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eba42980d115ffdd : q11EdgeS004G038082P06AtanPositive.lo = N3.frac (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5630ef3af5d88eef : q11EdgeS004G038082P06AtanPositive.hi = N3.frac (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P06AtanPositive_exact : atanP q11EdgeS004G038082P06AtanMagnitude = q11EdgeS004G038082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P06AtanMagnitude q11EdgeS004G038082P06AtanReduced q11EdgeS004G038082P06AtanShifted q11EdgeS004G038082P06AtanPositive
    q11EdgeS004G038082P06AtanReduced_exact q11EdgeS004G038082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P06AtanMagnitude = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hInt5 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (186503282697063428481 : Int) * 1 ≤ (1 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107474581072936571519 rfl
  have hBridge8 : q11EdgeS004G038082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P06AtanShifted.lo = N3.frac (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a63b06b8651edd9
  have hBridge10 : q11EdgeS004G038082P06AtanShifted.hi = N3.frac (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b2e2e59eaf797999
  have hBridge11 : q11EdgeS004G038082P06AtanPositive.lo = N3.frac (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eba42980d115ffdd
  have hBridge12 : q11EdgeS004G038082P06AtanPositive.hi = N3.frac (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5630ef3af5d88eef
  have hInt13 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G038082P06AtanShifted.lo = q11EdgeS004G038082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G038082P06AtanShifted.hi = q11EdgeS004G038082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G038082P06AtanValue_exact : atanI q11EdgeS004G038082P06AtanArgument = q11EdgeS004G038082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P06AtanArgument q11EdgeS004G038082P06AtanMagnitude q11EdgeS004G038082P06AtanPositive q11EdgeS004G038082P06AtanValue
    q11EdgeS004G038082P06AtanMagnitude_exact q11EdgeS004G038082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P06AtanArgument = N3.frac (186503282697063428481) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (186503282697063428481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186503282697063428481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P06AtanPositive.lo = N3.frac (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eba42980d115ffdd
  have hBridge10 : q11EdgeS004G038082P06AtanPositive.hi = N3.frac (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5630ef3af5d88eef
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (621597204579 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2133348217722439099908856220881103083618254415487586485536056593152715715848014698434928402310782474275333215377341166867959684817659904332609824328387400432615424 rfl
  have hInt13 : (2166136290927925656160294121748542898780562002743535607798219800300304168910542326741925321785972685252596783396217878938974766002369205973800059570257379004331949 : Int) * 1099511627776 < ((621597204579 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1698219913015515995180212797238522995462752406726366409776953629318381684684744351071100683461459277283635576921214515949920511466866942733502175671612599567384575 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P06AtanPositive.lo) = N3.frac (621597204579) 1099511627776 := root129_rdn_cert (621597204579 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((621597204581 : Int)-1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) < (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2136052814758288517003623550459351791260043624449870960744193357598279484924443599196756454469916282764525873205333345180300379703802372703068325188021215440142335 rfl
  have hInt17 : (2166136290931412906891356830142147884855220770852031100751277708108084186618421797331911832926739661873841918898511149640646909208029583918651220321313329191241811 : Int) * 1099511627776 ≤ (621597204581 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1695515315979666578085445467660274287820963197764081934568816864872817915608315450309272631302325468794442919093222337637579816580724474363043674811978784559857664 rfl
  have hBridge18 : (rup q11EdgeS004G038082P06AtanPositive.hi) = N3.frac (621597204581) 1099511627776 := root129_rup_cert (621597204581 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P06AtanValue.lo = N3.frac (621597204579) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082P06AtanValue.hi = N3.frac (621597204581) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (621597204579 : Int) * 1099511627776 = (621597204579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P06AtanPositive.lo) = q11EdgeS004G038082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (621597204581 : Int) * 1099511627776 = (621597204581 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P06AtanPositive.hi) = q11EdgeS004G038082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P06 : EV := ⟨⟨((36460481277 : Rat) / 549755813888), ((72920962567 : Rat) / 1099511627776)⟩, ⟨((57531969231 : Rat) / 274877906944), ((115063938469 : Rat) / 549755813888)⟩, ⟨((621597204579 : Rat) / 1099511627776), ((621597204581 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082P06AtU_exact : edge q11EdgeS004G038082P06U q11EdgeS004G038082Y = q11EdgeS004G038082P06 := by
  refine q11Edge082_exact q11EdgeS004G038082P06U q11EdgeS004G038082Y q11EdgeS004G038082P06LogArgument q11EdgeS004G038082P06AtanArgument q11EdgeS004G038082P06LogValue q11EdgeS004G038082P06AtanValue q11EdgeS004G038082P06
    q11EdgeS004G038082P06LogArgument_exact q11EdgeS004G038082P06AtanArgument_exact q11EdgeS004G038082P06LogValue_exact q11EdgeS004G038082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P06U = N3.frac (186503282697063428481) (282400206314498845000) := rfl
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
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (186503282697063428481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186503282697063428481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P06LogValue.lo = N3.frac (57531969231) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G038082P06LogValue.hi = N3.frac (115063938469) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (57531969231 : Int) * (274877906944 : Int) = (57531969231 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.lo) = N3.frac (57531969231) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (115063938469 : Int) * (549755813888 : Int) = (115063938469 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.hi) = N3.frac (115063938469) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P06AtanValue.lo = N3.frac (621597204579) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082P06AtanValue.hi = N3.frac (621597204581) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((57531969231 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-217345937713 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.lo) - (1 : Rat)) = N3.frac (-217345937713) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (186503282697063428481 : Int) * (-217345937713 : Int) * (77625577632283214713905479680000 : Int) = (-40535730864345978574641656203953 : Int) * 282400206314498845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.lo) - (1 : Rat))) = N3.frac (-40535730864345978574641656203953) (77625577632283214713905479680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (621597204579 : Int) * (485159860201770091961909248 : Int) = (285524716136778253441921875 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P06AtanValue.lo) = N3.frac (285524716136778253441921875) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-40535730864345978574641656203953 : Int) * 485159860201770091961909248 + (285524716136778253441921875 : Int) * 77625577632283214713905479680000) * (77625577632283214713905479680000 : Int) = (5148223717538541976065843796047 : Int) * 77625577632283214713905479680000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P06AtanValue.lo)) = N3.frac (5148223717538541976065843796047) (77625577632283214713905479680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((115063938469 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-434691875419 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.hi) - (1 : Rat)) = N3.frac (-434691875419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (186503282697063428481 : Int) * (-434691875419 : Int) * (155251155264566429427810959360000 : Int) = (-81071461727386434170403868408539 : Int) * 282400206314498845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.hi) - (1 : Rat))) = N3.frac (-81071461727386434170403868408539) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (621597204581 : Int) * (485159860201770091961909248 : Int) = (285524716137696934266203125 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P06AtanValue.hi) = N3.frac (285524716137696934266203125) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81071461727386434170403868408539 : Int) * 485159860201770091961909248 + (285524716137696934266203125 : Int) * 155251155264566429427810959360000) * (155251155264566429427810959360000 : Int) = (10296447436676584794781131591461 : Int) * 155251155264566429427810959360000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P06AtanValue.hi)) = N3.frac (10296447436676584794781131591461) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (77625577632283214713905479680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (72920962554 : Int) * 77625577632283214713905479680000 ≤ (5148223717538541976065843796047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69468046446416237905900021481472 rfl
  have hInt80 : (5148223717538541976065843796047 : Int) * 1099511627776 < ((72920962554 : Int)+1) * 77625577632283214713905479680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8157531185866976808005458198527 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P06AtanValue.lo))) = N3.frac (72920962554) 1099511627776 := root129_rdn_cert (72920962554 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (155251155264566429427810959360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((72920962567 : Int)-1) * 155251155264566429427810959360000 < (10296447436676584794781131591461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34592004848609138963434214260735 rfl
  have hInt84 : (10296447436676584794781131591461 : Int) * 1099511627776 ≤ (72920962567 : Int) * 155251155264566429427810959360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120659150415957290464376745099264 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P06AtanValue.hi))) = N3.frac (72920962567) 1099511627776 := root129_rup_cert (72920962567 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P06.g.lo = N3.frac (36460481277) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (72920962554 : Int) * 549755813888 = (36460481277 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P06AtanValue.lo))) = q11EdgeS004G038082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P06.g.hi = N3.frac (72920962567) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (72920962567 : Int) * 1099511627776 = (72920962567 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P06AtanValue.hi))) = q11EdgeS004G038082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P06.l.lo = N3.frac (57531969231) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (57531969231 : Int) * 274877906944 = (57531969231 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.lo) = q11EdgeS004G038082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P06.l.hi = N3.frac (115063938469) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (115063938469 : Int) * 549755813888 = (115063938469 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P06LogValue.hi) = q11EdgeS004G038082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P06.a.lo = N3.frac (621597204579) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (621597204579 : Int) * 1099511627776 = (621597204579 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082P06AtanValue.lo = q11EdgeS004G038082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P06.a.hi = N3.frac (621597204581) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (621597204581 : Int) * 1099511627776 = (621597204581 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082P06AtanValue.hi = q11EdgeS004G038082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P06_exact : edge (q11EdgeS004G038082X - pinnedEdge 6) q11EdgeS004G038082Y = q11EdgeS004G038082P06 := by
  rw [q11EdgeS004G038082P06U_exact]
  exact q11EdgeS004G038082P06AtU_exact

end Li2Lean.P0.Q11Data
end
