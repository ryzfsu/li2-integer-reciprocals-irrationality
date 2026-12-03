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
def q11EdgeS004G038082P00U : Rat := ((398303437432937562231 : Rat) / 282400206314498845000)
def q11EdgeS004G038082P00LogArgument : Rat := ((245068612657666685886352308684520997697361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082P00AtanArgument : Rat := ((398303437432937562231 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082P00U_exact : q11EdgeS004G038082X - pinnedEdge 0 = q11EdgeS004G038082P00U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (8 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (398303437432937562231 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 0) = N3.frac (398303437432937562231) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P00U = N3.frac (398303437432937562231) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (398303437432937562231 : Int) * 282400206314498845000 = (398303437432937562231 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 0) = q11EdgeS004G038082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P00LogArgument_exact : q11EdgeS004G038082P00U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P00LogArgument := by
  have hBridge1 : q11EdgeS004G038082P00U = N3.frac (398303437432937562231) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (398303437432937562231 : Int) * (398303437432937562231 : Int) * (79749876526471513328433663506334025000000 : Int) = (158645628270894007273452308684520997697361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082P00U * q11EdgeS004G038082P00U) = N3.frac (158645628270894007273452308684520997697361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00U ^ 2) = (q11EdgeS004G038082P00U * q11EdgeS004G038082P00U) := pow_two q11EdgeS004G038082P00U
  have hBridge8 : (q11EdgeS004G038082P00U ^ 2) = N3.frac (158645628270894007273452308684520997697361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((158645628270894007273452308684520997697361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (245068612657666685886352308684520997697361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P00U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (245068612657666685886352308684520997697361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P00LogArgument = N3.frac (245068612657666685886352308684520997697361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245068612657666685886352308684520997697361 : Int) * 79749876526471513328433663506334025000000 = (245068612657666685886352308684520997697361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082P00U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P00AtanArgument_exact : q11EdgeS004G038082P00U / q11EdgeS004G038082Y = q11EdgeS004G038082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P00U = N3.frac (398303437432937562231) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (398303437432937562231 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (398303437432937562231 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P00U / q11EdgeS004G038082Y) = N3.frac (398303437432937562231) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P00AtanArgument = N3.frac (398303437432937562231) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398303437432937562231 : Int) * 293977863770000000000 = (398303437432937562231 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P00U / q11EdgeS004G038082Y) = q11EdgeS004G038082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P00LogK : Int := 2
def q11EdgeS004G038082P00LogDown : Rat := ((422345151109 : Rat) / 549755813888)
def q11EdgeS004G038082P00LogUp : Rat := ((844690302219 : Rat) / 1099511627776)
def q11EdgeS004G038082P00LogY : Rat := ((-127410662779 : Rat) / 972100964997)
theorem q11EdgeS004G038082P00LogK_exact : logRed q11EdgeS004G038082P00LogArgument = q11EdgeS004G038082P00LogK := by
  have hBridge1 : q11EdgeS004G038082P00LogArgument = N3.frac (245068612657666685886352308684520997697361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9234268530874046130656049669543825576241 : Int) * 245068612657666685886352308684520997697361 + (-28376587856138952010780442264334042110718 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P00LogArgument.num = (245068612657666685886352308684520997697361 : Int) ∧ q11EdgeS004G038082P00LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (9234268530874046130656049669543825576241) (-28376587856138952010780442264334042110718) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 245068612657666685886352308684520997697361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (245068612657666685886352308684520997697361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 245068612657666685886352308684520997697361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 79749876526471513328433663506334025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (79749876526471513328433663506334025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 79749876526471513328433663506334025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318999506105886053313734654025336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245068612657666685886352308684520997697361 : Int) * 1 * (318999506105886053313734654025336100000000 : Int) = (245068612657666685886352308684520997697361 : Int) * 79749876526471513328433663506334025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P00LogArgument / pow2z (2 : Int)) = N3.frac (245068612657666685886352308684520997697361) (318999506105886053313734654025336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (318999506105886053313734654025336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318999506105886053313734654025336099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (245068612657666685886352308684520997697361 : Int) * 3 ≤ (4 : Int) * 318999506105886053313734654025336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540792186450544155595881690047781406907917 rfl
  have hBridge42 : (q11EdgeS004G038082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (318999506105886053313734654025336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318999506105886053313734654025336099999999 rfl
  have hInt45 : (2 : Int) * 318999506105886053313734654025336100000000 ≤ (245068612657666685886352308684520997697361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97206825761227951031587618002890793092083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 245068612657666685886352308684520997697361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G038082P00LogDown_exact : rdn (q11EdgeS004G038082P00LogArgument / pow2z q11EdgeS004G038082P00LogK) = q11EdgeS004G038082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogArgument = N3.frac (245068612657666685886352308684520997697361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318999506105886053313734654025336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245068612657666685886352308684520997697361 : Int) * 1 * (318999506105886053313734654025336100000000 : Int) = (245068612657666685886352308684520997697361 : Int) * 79749876526471513328433663506334025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P00LogArgument / pow2z q11EdgeS004G038082P00LogK) = N3.frac (245068612657666685886352308684520997697361) (318999506105886053313734654025336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (318999506105886053313734654025336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (844690302218 : Int) * 318999506105886053313734654025336100000000 ≤ (245068612657666685886352308684520997697361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63508562700726985812482895051471129499136 rfl
  have hInt18 : (245068612657666685886352308684520997697361 : Int) * 1099511627776 < ((844690302218 : Int)+1) * 318999506105886053313734654025336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255490943405159067501251758973864970500863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P00LogArgument / pow2z q11EdgeS004G038082P00LogK)) = N3.frac (844690302218) 1099511627776 := root129_rdn_cert (844690302218 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P00LogDown = N3.frac (422345151109) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (844690302218 : Int) * 549755813888 = (422345151109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P00LogArgument / pow2z q11EdgeS004G038082P00LogK)) = q11EdgeS004G038082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P00LogUp_exact : rup (q11EdgeS004G038082P00LogArgument / pow2z q11EdgeS004G038082P00LogK) = q11EdgeS004G038082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogArgument = N3.frac (245068612657666685886352308684520997697361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318999506105886053313734654025336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245068612657666685886352308684520997697361 : Int) * 1 * (318999506105886053313734654025336100000000 : Int) = (245068612657666685886352308684520997697361 : Int) * 79749876526471513328433663506334025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P00LogArgument / pow2z q11EdgeS004G038082P00LogK) = N3.frac (245068612657666685886352308684520997697361) (318999506105886053313734654025336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (318999506105886053313734654025336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((844690302219 : Int)-1) * 318999506105886053313734654025336100000000 < (245068612657666685886352308684520997697361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63508562700726985812482895051471129499135 rfl
  have hInt18 : (245068612657666685886352308684520997697361 : Int) * 1099511627776 ≤ (844690302219 : Int) * 318999506105886053313734654025336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255490943405159067501251758973864970500864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P00LogArgument / pow2z q11EdgeS004G038082P00LogK)) = N3.frac (844690302219) 1099511627776 := root129_rup_cert (844690302219 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P00LogUp = N3.frac (844690302219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (844690302219 : Int) * 1099511627776 = (844690302219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P00LogArgument / pow2z q11EdgeS004G038082P00LogK)) = q11EdgeS004G038082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P00LogY_exact : logCoordinate q11EdgeS004G038082P00LogDown = q11EdgeS004G038082P00LogY := by
  have hBridge1 : q11EdgeS004G038082P00LogDown = N3.frac (422345151109) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((422345151109 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127410662779 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P00LogDown - (1 : Rat)) = N3.frac (-127410662779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((422345151109 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (972100964997 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P00LogDown + (1 : Rat)) = N3.frac (972100964997) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-127410662779 : Int) * 549755813888 * (972100964997 : Int) = (-127410662779 : Int) * 549755813888 * (972100964997 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P00LogDown - (1 : Rat)) / (q11EdgeS004G038082P00LogDown + (1 : Rat))) = N3.frac (-127410662779) (972100964997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P00LogDown = ((q11EdgeS004G038082P00LogDown - (1 : Rat)) / (q11EdgeS004G038082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P00LogDown = N3.frac (-127410662779) (972100964997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt23 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-127410662779 : Int) * 972100964997 = (-127410662779 : Int) * 972100964997 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P00LogDown = q11EdgeS004G038082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P00LogH0 : Rat := ((291796477395903458261296176030887226421501677740655831325793677864688435980148679897539645759782043858648867412313463720108 : Rat) / 290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865)
def q11EdgeS004G038082P00LogH1 : Rat := ((103404397820070321355972223003833770091218701041828741015922395840749601431599927836795383989754923 : Rat) / 307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985)
def q11EdgeS004G038082P00LogH2 : Rat := ((65784996275788824404078872554803205409426044516632739129011794042502842208 : Rat) / 324884487317387144935019637694724431848434357139194209687475096839691830665)
def q11EdgeS004G038082P00LogH3 : Rat := ((9955954757196413291666122476102043431558807628615 : Rat) / 68760056073057760726429883905833562003541925066237)
def q11EdgeS004G038082P00LogH4 : Rat := ((1171209382281904590592852 : Rat) / 10394783147629084811310099)
def q11EdgeS004G038082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P00LogP1 : Rat := ((16233476989784056002841 : Rat) / 944980286148098619210009)
def q11EdgeS004G038082P00LogP2 : Rat := ((263525775177848416282028128067089006200071281 : Rat) / 892987741208542347096491998777059246799245780081)
def q11EdgeS004G038082P00LogP3 : Rat := ((4277939607564608614175916396384523627000746919957055863910138509321 : Rat) / 843855811213992584246804253752530991814115213348556388798636615168030729)
def q11EdgeS004G038082P00LogP4 : Rat := ((69445834183085908498118221215383332473600886749955620486355720446897138782901889480980961 : Rat) / 797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561)
def q11EdgeS004G038082P00LogP5 : Rat := ((1127347351247484131777910913889084586620738905624225226355595899575895537434626274369327278681730705373282910201 : Rat) / 753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049)
def q11EdgeS004G038082P00LogP6 : Rat := ((18300767285970037555391851722429779273063607305634302266974509132101942032726920018983237425918556174669268626801838504195052003881041 : Rat) / 712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441)
theorem q11EdgeS004G038082P00LogH6_exact : hsum (q11EdgeS004G038082P00LogY ^ 2) 6 0 = q11EdgeS004G038082P00LogH6 := by
  have hBridge1 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt2 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge6 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge8 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P00LogH5_exact : hsum (q11EdgeS004G038082P00LogY ^ 2) 5 1 = q11EdgeS004G038082P00LogH5 := by
  have hBridge1 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt2 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge6 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge8 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16233476989784056002841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 944980286148098619210009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH6)) = q11EdgeS004G038082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 5 0 q11EdgeS004G038082P00LogH6 q11EdgeS004G038082P00LogH5 q11EdgeS004G038082P00LogH6_exact hBridge32
theorem q11EdgeS004G038082P00LogH4_exact : hsum (q11EdgeS004G038082P00LogY ^ 2) 4 2 = q11EdgeS004G038082P00LogH4 := by
  have hBridge1 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt2 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge6 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge8 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogH4 = N3.frac (1171209382281904590592852) (10394783147629084811310099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10394783147629084811310099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16233476989784056002841 : Int) * (1 : Int) * (10394783147629084811310099 : Int) = (16233476989784056002841 : Int) * 944980286148098619210009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH5) = N3.frac (16233476989784056002841) (10394783147629084811310099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10394783147629084811310099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10394783147629084811310099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10394783147629084811310099 + (16233476989784056002841 : Int) * 9) * (10394783147629084811310099 : Int) = (1171209382281904590592852 : Int) * 9 * 10394783147629084811310099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH5)) = N3.frac (1171209382281904590592852) (10394783147629084811310099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10394783147629084811310099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10394783147629084811310099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1171209382281904590592852 : Int) * 10394783147629084811310099 = (1171209382281904590592852 : Int) * 10394783147629084811310099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH5)) = q11EdgeS004G038082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 4 1 q11EdgeS004G038082P00LogH5 q11EdgeS004G038082P00LogH4 q11EdgeS004G038082P00LogH5_exact hBridge32
theorem q11EdgeS004G038082P00LogH3_exact : hsum (q11EdgeS004G038082P00LogY ^ 2) 3 3 = q11EdgeS004G038082P00LogH3 := by
  have hBridge1 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt2 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge6 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge8 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogH3 = N3.frac (9955954757196413291666122476102043431558807628615) (68760056073057760726429883905833562003541925066237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P00LogH4 = N3.frac (1171209382281904590592852) (10394783147629084811310099) := rfl
  have hInt19 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10394783147629084811310099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9822865153293965818061411986547651714791703580891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16233476989784056002841 : Int) * (1171209382281904590592852 : Int) * (9822865153293965818061411986547651714791703580891 : Int) = (19012800557492496229244355650627388109586292532 : Int) * 944980286148098619210009 * 10394783147629084811310099 := rfl
  have hBridge23 : ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH4) = N3.frac (19012800557492496229244355650627388109586292532) (9822865153293965818061411986547651714791703580891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9822865153293965818061411986547651714791703580891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68760056073057760726429883905833562003541925066237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9822865153293965818061411986547651714791703580891 + (19012800557492496229244355650627388109586292532 : Int) * 7) * (68760056073057760726429883905833562003541925066237 : Int) = (9955954757196413291666122476102043431558807628615 : Int) * 7 * 9822865153293965818061411986547651714791703580891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH4)) = N3.frac (9955954757196413291666122476102043431558807628615) (68760056073057760726429883905833562003541925066237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68760056073057760726429883905833562003541925066237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68760056073057760726429883905833562003541925066237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9955954757196413291666122476102043431558807628615 : Int) * 68760056073057760726429883905833562003541925066237 = (9955954757196413291666122476102043431558807628615 : Int) * 68760056073057760726429883905833562003541925066237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH4)) = q11EdgeS004G038082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 3 2 q11EdgeS004G038082P00LogH4 q11EdgeS004G038082P00LogH3 q11EdgeS004G038082P00LogH4_exact hBridge32
theorem q11EdgeS004G038082P00LogH2_exact : hsum (q11EdgeS004G038082P00LogY ^ 2) 2 4 = q11EdgeS004G038082P00LogH2 := by
  have hBridge1 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt2 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge6 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge8 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogH2 = N3.frac (65784996275788824404078872554803205409426044516632739129011794042502842208) (324884487317387144935019637694724431848434357139194209687475096839691830665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P00LogH3 = N3.frac (9955954757196413291666122476102043431558807628615) (68760056073057760726429883905833562003541925066237) := rfl
  have hInt19 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68760056073057760726429883905833562003541925066237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64976897463477428987003927538944886369686871427838841937495019367938366133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16233476989784056002841 : Int) * (9955954757196413291666122476102043431558807628615 : Int) * (64976897463477428987003927538944886369686871427838841937495019367938366133 : Int) = (161619762462279083414989003171663807947834617758779438303354934912895215 : Int) * 944980286148098619210009 * 68760056073057760726429883905833562003541925066237 := rfl
  have hBridge23 : ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH3) = N3.frac (161619762462279083414989003171663807947834617758779438303354934912895215) (64976897463477428987003927538944886369686871427838841937495019367938366133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64976897463477428987003927538944886369686871427838841937495019367938366133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (324884487317387144935019637694724431848434357139194209687475096839691830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64976897463477428987003927538944886369686871427838841937495019367938366133 + (161619762462279083414989003171663807947834617758779438303354934912895215 : Int) * 5) * (324884487317387144935019637694724431848434357139194209687475096839691830665 : Int) = (65784996275788824404078872554803205409426044516632739129011794042502842208 : Int) * 5 * 64976897463477428987003927538944886369686871427838841937495019367938366133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH3)) = N3.frac (65784996275788824404078872554803205409426044516632739129011794042502842208) (324884487317387144935019637694724431848434357139194209687475096839691830665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324884487317387144935019637694724431848434357139194209687475096839691830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324884487317387144935019637694724431848434357139194209687475096839691830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65784996275788824404078872554803205409426044516632739129011794042502842208 : Int) * 324884487317387144935019637694724431848434357139194209687475096839691830665 = (65784996275788824404078872554803205409426044516632739129011794042502842208 : Int) * 324884487317387144935019637694724431848434357139194209687475096839691830665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH3)) = q11EdgeS004G038082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 2 3 q11EdgeS004G038082P00LogH3 q11EdgeS004G038082P00LogH2 q11EdgeS004G038082P00LogH3_exact hBridge32
theorem q11EdgeS004G038082P00LogH1_exact : hsum (q11EdgeS004G038082P00LogY ^ 2) 1 5 = q11EdgeS004G038082P00LogH1 := by
  have hBridge1 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt2 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge6 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge8 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogH1 = N3.frac (103404397820070321355972223003833770091218701041828741015922395840749601431599927836795383989754923) (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P00LogH2 = N3.frac (65784996275788824404078872554803205409426044516632739129011794042502842208) (324884487317387144935019637694724431848434357139194209687475096839691830665) := rfl
  have hInt19 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (324884487317387144935019637694724431848434357139194209687475096839691830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16233476989784056002841 : Int) * (65784996275788824404078872554803205409426044516632739129011794042502842208 : Int) * (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 : Int) = (1067919223316047700013881072285941991069174876306736051742565252280867260005977067036986222712928 : Int) * 944980286148098619210009 * 324884487317387144935019637694724431848434357139194209687475096839691830665 := rfl
  have hBridge23 : ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH2) = N3.frac (1067919223316047700013881072285941991069174876306736051742565252280867260005977067036986222712928) (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 + (1067919223316047700013881072285941991069174876306736051742565252280867260005977067036986222712928 : Int) * 3) * (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 : Int) = (103404397820070321355972223003833770091218701041828741015922395840749601431599927836795383989754923 : Int) * 3 * 307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH2)) = N3.frac (103404397820070321355972223003833770091218701041828741015922395840749601431599927836795383989754923) (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103404397820070321355972223003833770091218701041828741015922395840749601431599927836795383989754923 : Int) * 307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 = (103404397820070321355972223003833770091218701041828741015922395840749601431599927836795383989754923 : Int) * 307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH2)) = q11EdgeS004G038082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 1 4 q11EdgeS004G038082P00LogH2 q11EdgeS004G038082P00LogH1 q11EdgeS004G038082P00LogH2_exact hBridge32
theorem q11EdgeS004G038082P00LogH0_exact : hsum (q11EdgeS004G038082P00LogY ^ 2) 0 6 = q11EdgeS004G038082P00LogH0 := by
  have hBridge1 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt2 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge6 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge8 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P00LogH0 = N3.frac (291796477395903458261296176030887226421501677740655831325793677864688435980148679897539645759782043858648867412313463720108) (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P00LogH1 = N3.frac (103404397820070321355972223003833770091218701041828741015922395840749601431599927836795383989754923) (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985) := rfl
  have hInt19 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16233476989784056002841 : Int) * (103404397820070321355972223003833770091218701041828741015922395840749601431599927836795383989754923 : Int) * (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 : Int) = (1678612912654588162924995309943809905808726190325529504454021100516373466570349182076302544186287390843773818822581736243 : Int) * 944980286148098619210009 * 307009435790262820967875025794643484300448578496566014892539491765406202514781852309275193301125985 := rfl
  have hBridge23 : ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH1) = N3.frac (1678612912654588162924995309943809905808726190325529504454021100516373466570349182076302544186287390843773818822581736243) (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 + (1678612912654588162924995309943809905808726190325529504454021100516373466570349182076302544186287390843773818822581736243 : Int) * 1) * (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 : Int) = (291796477395903458261296176030887226421501677740655831325793677864688435980148679897539645759782043858648867412313463720108 : Int) * 1 * 290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH1)) = N3.frac (291796477395903458261296176030887226421501677740655831325793677864688435980148679897539645759782043858648867412313463720108) (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (291796477395903458261296176030887226421501677740655831325793677864688435980148679897539645759782043858648867412313463720108 : Int) * 290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 = (291796477395903458261296176030887226421501677740655831325793677864688435980148679897539645759782043858648867412313463720108 : Int) * 290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P00LogY ^ 2) * q11EdgeS004G038082P00LogH1)) = q11EdgeS004G038082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 0 5 q11EdgeS004G038082P00LogH1 q11EdgeS004G038082P00LogH0 q11EdgeS004G038082P00LogH1_exact hBridge32
theorem q11EdgeS004G038082P00LogP0_exact : (q11EdgeS004G038082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P00LogP0 := by
  have hBridge1 : q11EdgeS004G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P00LogP1_exact : (q11EdgeS004G038082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P00LogP1 := by
  have hBridge1 : q11EdgeS004G038082P00LogP1 = N3.frac (16233476989784056002841) (944980286148098619210009) := rfl
  have hBridge2 : q11EdgeS004G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt4 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge8 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge10 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16233476989784056002841 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 1 * 944980286148098619210009 := rfl
  have hBridge15 : (q11EdgeS004G038082P00LogP0 * (q11EdgeS004G038082P00LogY ^ 2)) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16233476989784056002841 : Int) * 944980286148098619210009 = (16233476989784056002841 : Int) * 944980286148098619210009 := rfl
  have hBridge19 : (q11EdgeS004G038082P00LogP0 * (q11EdgeS004G038082P00LogY ^ 2)) = q11EdgeS004G038082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 0 q11EdgeS004G038082P00LogP0 q11EdgeS004G038082P00LogP1 q11EdgeS004G038082P00LogP0_exact hBridge19
theorem q11EdgeS004G038082P00LogP2_exact : (q11EdgeS004G038082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P00LogP2 := by
  have hBridge1 : q11EdgeS004G038082P00LogP2 = N3.frac (263525775177848416282028128067089006200071281) (892987741208542347096491998777059246799245780081) := rfl
  have hBridge2 : q11EdgeS004G038082P00LogP1 = N3.frac (16233476989784056002841) (944980286148098619210009) := rfl
  have hBridge3 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt4 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge8 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge10 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge9.trans hBridge8
  have hInt11 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892987741208542347096491998777059246799245780081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16233476989784056002841 : Int) * (16233476989784056002841 : Int) * (892987741208542347096491998777059246799245780081 : Int) = (263525775177848416282028128067089006200071281 : Int) * 944980286148098619210009 * 944980286148098619210009 := rfl
  have hBridge15 : (q11EdgeS004G038082P00LogP1 * (q11EdgeS004G038082P00LogY ^ 2)) = N3.frac (263525775177848416282028128067089006200071281) (892987741208542347096491998777059246799245780081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892987741208542347096491998777059246799245780081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892987741208542347096491998777059246799245780081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263525775177848416282028128067089006200071281 : Int) * 892987741208542347096491998777059246799245780081 = (263525775177848416282028128067089006200071281 : Int) * 892987741208542347096491998777059246799245780081 := rfl
  have hBridge19 : (q11EdgeS004G038082P00LogP1 * (q11EdgeS004G038082P00LogY ^ 2)) = q11EdgeS004G038082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 1 q11EdgeS004G038082P00LogP1 q11EdgeS004G038082P00LogP2 q11EdgeS004G038082P00LogP1_exact hBridge19
theorem q11EdgeS004G038082P00LogP3_exact : (q11EdgeS004G038082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P00LogP3 := by
  have hBridge1 : q11EdgeS004G038082P00LogP3 = N3.frac (4277939607564608614175916396384523627000746919957055863910138509321) (843855811213992584246804253752530991814115213348556388798636615168030729) := rfl
  have hBridge2 : q11EdgeS004G038082P00LogP2 = N3.frac (263525775177848416282028128067089006200071281) (892987741208542347096491998777059246799245780081) := rfl
  have hBridge3 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt4 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge8 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge10 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge9.trans hBridge8
  have hInt11 : (892987741208542347096491998777059246799245780081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843855811213992584246804253752530991814115213348556388798636615168030729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263525775177848416282028128067089006200071281 : Int) * (16233476989784056002841 : Int) * (843855811213992584246804253752530991814115213348556388798636615168030729 : Int) = (4277939607564608614175916396384523627000746919957055863910138509321 : Int) * 892987741208542347096491998777059246799245780081 * 944980286148098619210009 := rfl
  have hBridge15 : (q11EdgeS004G038082P00LogP2 * (q11EdgeS004G038082P00LogY ^ 2)) = N3.frac (4277939607564608614175916396384523627000746919957055863910138509321) (843855811213992584246804253752530991814115213348556388798636615168030729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843855811213992584246804253752530991814115213348556388798636615168030729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843855811213992584246804253752530991814115213348556388798636615168030729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4277939607564608614175916396384523627000746919957055863910138509321 : Int) * 843855811213992584246804253752530991814115213348556388798636615168030729 = (4277939607564608614175916396384523627000746919957055863910138509321 : Int) * 843855811213992584246804253752530991814115213348556388798636615168030729 := rfl
  have hBridge19 : (q11EdgeS004G038082P00LogP2 * (q11EdgeS004G038082P00LogY ^ 2)) = q11EdgeS004G038082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 2 q11EdgeS004G038082P00LogP2 q11EdgeS004G038082P00LogP3 q11EdgeS004G038082P00LogP2_exact hBridge19
theorem q11EdgeS004G038082P00LogP4_exact : (q11EdgeS004G038082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P00LogP4 := by
  have hBridge1 : q11EdgeS004G038082P00LogP4 = N3.frac (69445834183085908498118221215383332473600886749955620486355720446897138782901889480980961) (797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561) := rfl
  have hBridge2 : q11EdgeS004G038082P00LogP3 = N3.frac (4277939607564608614175916396384523627000746919957055863910138509321) (843855811213992584246804253752530991814115213348556388798636615168030729) := rfl
  have hBridge3 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt4 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge8 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge10 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge9.trans hBridge8
  have hInt11 : (843855811213992584246804253752530991814115213348556388798636615168030729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4277939607564608614175916396384523627000746919957055863910138509321 : Int) * (16233476989784056002841 : Int) * (797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561 : Int) = (69445834183085908498118221215383332473600886749955620486355720446897138782901889480980961 : Int) * 843855811213992584246804253752530991814115213348556388798636615168030729 * 944980286148098619210009 := rfl
  have hBridge15 : (q11EdgeS004G038082P00LogP3 * (q11EdgeS004G038082P00LogY ^ 2)) = N3.frac (69445834183085908498118221215383332473600886749955620486355720446897138782901889480980961) (797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69445834183085908498118221215383332473600886749955620486355720446897138782901889480980961 : Int) * 797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561 = (69445834183085908498118221215383332473600886749955620486355720446897138782901889480980961 : Int) * 797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561 := rfl
  have hBridge19 : (q11EdgeS004G038082P00LogP3 * (q11EdgeS004G038082P00LogY ^ 2)) = q11EdgeS004G038082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 3 q11EdgeS004G038082P00LogP3 q11EdgeS004G038082P00LogP4 q11EdgeS004G038082P00LogP3_exact hBridge19
theorem q11EdgeS004G038082P00LogP5_exact : (q11EdgeS004G038082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P00LogP5 := by
  have hBridge1 : q11EdgeS004G038082P00LogP5 = N3.frac (1127347351247484131777910913889084586620738905624225226355595899575895537434626274369327278681730705373282910201) (753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049) := rfl
  have hBridge2 : q11EdgeS004G038082P00LogP4 = N3.frac (69445834183085908498118221215383332473600886749955620486355720446897138782901889480980961) (797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561) := rfl
  have hBridge3 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt4 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge8 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge10 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge9.trans hBridge8
  have hInt11 : (797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69445834183085908498118221215383332473600886749955620486355720446897138782901889480980961 : Int) * (16233476989784056002841 : Int) * (753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049 : Int) = (1127347351247484131777910913889084586620738905624225226355595899575895537434626274369327278681730705373282910201 : Int) * 797427105948734599916558508557515543637528775315755882837764913676379746791641174829286216366561 * 944980286148098619210009 := rfl
  have hBridge15 : (q11EdgeS004G038082P00LogP4 * (q11EdgeS004G038082P00LogY ^ 2)) = N3.frac (1127347351247484131777910913889084586620738905624225226355595899575895537434626274369327278681730705373282910201) (753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1127347351247484131777910913889084586620738905624225226355595899575895537434626274369327278681730705373282910201 : Int) * 753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049 = (1127347351247484131777910913889084586620738905624225226355595899575895537434626274369327278681730705373282910201 : Int) * 753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049 := rfl
  have hBridge19 : (q11EdgeS004G038082P00LogP4 * (q11EdgeS004G038082P00LogY ^ 2)) = q11EdgeS004G038082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 4 q11EdgeS004G038082P00LogP4 q11EdgeS004G038082P00LogP5 q11EdgeS004G038082P00LogP4_exact hBridge19
theorem q11EdgeS004G038082P00LogP6_exact : (q11EdgeS004G038082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P00LogP6 := by
  have hBridge1 : q11EdgeS004G038082P00LogP6 = N3.frac (18300767285970037555391851722429779273063607305634302266974509132101942032726920018983237425918556174669268626801838504195052003881041) (712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441) := rfl
  have hBridge2 : q11EdgeS004G038082P00LogP5 = N3.frac (1127347351247484131777910913889084586620738905624225226355595899575895537434626274369327278681730705373282910201) (753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049) := rfl
  have hBridge3 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hInt4 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge8 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge10 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge9.trans hBridge8
  have hInt11 : (753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1127347351247484131777910913889084586620738905624225226355595899575895537434626274369327278681730705373282910201 : Int) * (16233476989784056002841 : Int) * (712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441 : Int) = (18300767285970037555391851722429779273063607305634302266974509132101942032726920018983237425918556174669268626801838504195052003881041 : Int) * 753552894761685376878886183690762120819981692338520264471012095491356006528774884975229462897651315500792450892184109049 * 944980286148098619210009 := rfl
  have hBridge15 : (q11EdgeS004G038082P00LogP5 * (q11EdgeS004G038082P00LogY ^ 2)) = N3.frac (18300767285970037555391851722429779273063607305634302266974509132101942032726920018983237425918556174669268626801838504195052003881041) (712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18300767285970037555391851722429779273063607305634302266974509132101942032726920018983237425918556174669268626801838504195052003881041 : Int) * 712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441 = (18300767285970037555391851722429779273063607305634302266974509132101942032726920018983237425918556174669268626801838504195052003881041 : Int) * 712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441 := rfl
  have hBridge19 : (q11EdgeS004G038082P00LogP5 * (q11EdgeS004G038082P00LogY ^ 2)) = q11EdgeS004G038082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00LogY ^ 2) 5 q11EdgeS004G038082P00LogP5 q11EdgeS004G038082P00LogP6 q11EdgeS004G038082P00LogP5_exact hBridge19
def q11EdgeS004G038082P00LogPositive : QI := ⟨((617179532437 : Rat) / 549755813888), ((1234359064891 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P00LogPositive_exact : logPos q11EdgeS004G038082P00LogArgument q11EdgeS004G038082P00LogK = q11EdgeS004G038082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P00LogArgument q11EdgeS004G038082P00LogK q11EdgeS004G038082P00LogDown q11EdgeS004G038082P00LogUp q11EdgeS004G038082P00LogY q11EdgeS004G038082P00LogH0 q11EdgeS004G038082P00LogP6 q11EdgeS004G038082P00LogPositive
    q11EdgeS004G038082P00LogDown_exact q11EdgeS004G038082P00LogUp_exact q11EdgeS004G038082P00LogY_exact q11EdgeS004G038082P00LogH0_exact q11EdgeS004G038082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P00LogDown = N3.frac (422345151109) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082P00LogUp = N3.frac (844690302219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P00LogY = N3.frac (-127410662779) (972100964997) := rfl
  have hBridge7 : q11EdgeS004G038082P00LogH0 = N3.frac (291796477395903458261296176030887226421501677740655831325793677864688435980148679897539645759782043858648867412313463720108) (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865) := rfl
  have hBridge8 : q11EdgeS004G038082P00LogP6 = N3.frac (18300767285970037555391851722429779273063607305634302266974509132101942032726920018983237425918556174669268626801838504195052003881041) (712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (422345151109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422345151108 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (972100964997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972100964996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-127410662779 : Int) * 1 < (0 : Int) * 972100964997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127410662778 rfl
  have hBridge16 : q11EdgeS004G038082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082P00LogY) = N3.frac (127410662779) (972100964997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-127410662779) (972100964997))
  have hInt18 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-127410662779 : Int) * (291796477395903458261296176030887226421501677740655831325793677864688435980148679897539645759782043858648867412313463720108 : Int) * (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 : Int) = (-37177982581589551596569908751713595093768569177397430743350602774947975108567653792707440077682707230613698788440553078284131229460132 : Int) * 972100964997 * 290117864483248870098371180720943416515692951550330301821339656764172062513578330715463343215595756467805093593490881983865 := rfl
  have hBridge22 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0) = N3.frac (-37177982581589551596569908751713595093768569177397430743350602774947975108567653792707440077682707230613698788440553078284131229460132) (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37177982581589551596569908751713595093768569177397430743350602774947975108567653792707440077682707230613698788440553078284131229460132 : Int) * (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 : Int) = (-74355965163179103193139817503427190187537138354794861486701205549895950217135307585414880155365414461227397576881106156568262458920264 : Int) * 1 * 282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) = N3.frac (-74355965163179103193139817503427190187537138354794861486701205549895950217135307585414880155365414461227397576881106156568262458920264) (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (692225932906539728808403684823259464695575365592877691464725199814999932592758591027973583825324558143308487987451979949600092522793444772987742990375750677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127410662779 : Int) * (18300767285970037555391851722429779273063607305634302266974509132101942032726920018983237425918556174669268626801838504195052003881041 : Int) * (692225932906539728808403684823259464695575365592877691464725199814999932592758591027973583825324558143308487987451979949600092522793444772987742990375750677 : Int) = (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939 : Int) * 972100964997 * 712092630119625492500938481529809282866173055842482586808513915604872868673238288199820168566465746332231945913610605033542914277318995888271441 := rfl
  have hBridge32 : ((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) = N3.frac (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939) (692225932906539728808403684823259464695575365592877691464725199814999932592758591027973583825324558143308487987451979949600092522793444772987742990375750677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (972100964997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-127410662779 : Int) * (-127410662779 : Int) * (944980286148098619210009 : Int) = (16233476989784056002841 : Int) * 972100964997 * 972100964997 := rfl
  have hBridge37 : (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) = N3.frac (16233476989784056002841) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082P00LogY ^ 2) = (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogY) := pow_two q11EdgeS004G038082P00LogY
  have hBridge39 : (q11EdgeS004G038082P00LogY ^ 2) = N3.frac (16233476989784056002841) (944980286148098619210009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 944980286148098619210009 - (16233476989784056002841 : Int) * 1) * (944980286148098619210009 : Int) = (928746809158314563207168 : Int) * 1 * 944980286148098619210009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2)) = N3.frac (928746809158314563207168) (944980286148098619210009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (692225932906539728808403684823259464695575365592877691464725199814999932592758591027973583825324558143308487987451979949600092522793444772987742990375750677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (944980286148098619210009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (680334432186059090510511091883563524638510200081191303073763468857185168836724916851930007629426612791932429796668256008737786642078480505768958789947490304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (928746809158314563207168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939 : Int) * 944980286148098619210009 * (680334432186059090510511091883563524638510200081191303073763468857185168836724916851930007629426612791932429796668256008737786642078480505768958789947490304 : Int) = (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939 : Int) * 692225932906539728808403684823259464695575365592877691464725199814999932592758591027973583825324558143308487987451979949600092522793444772987742990375750677 * (928746809158314563207168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))) = N3.frac (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939) (680334432186059090510511091883563524638510200081191303073763468857185168836724916851930007629426612791932429796668256008737786642078480505768958789947490304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (680334432186059090510511091883563524638510200081191303073763468857185168836724916851930007629426612791932429796668256008737786642078480505768958789947490304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939 : Int) * (340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152 : Int) = (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939 : Int) * 1 * 680334432186059090510511091883563524638510200081191303073763468857185168836724916851930007629426612791932429796668256008737786642078480505768958789947490304 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2)))) = N3.frac (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939) (340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G038082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G038082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G038082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((844690302219 : Int) * 549755813888 - (422345151109 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G038082P00LogUp - q11EdgeS004G038082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (844690302218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (422345151109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (844690302218 : Int) = (1 : Int) * 1099511627776 * (422345151109 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082P00LogUp - q11EdgeS004G038082P00LogDown) / q11EdgeS004G038082P00LogDown) = N3.frac (1) (844690302218) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18709196885116624989039055026797996927559030502232760834528495393572592143009935213428075209809231851778141819408377040240289132657158213908646366723555983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-74355965163179103193139817503427190187537138354794861486701205549895950217135307585414880155365414461227397576881106156568262458920264 : Int) * 340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152 - (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939 : Int) * 282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405) * (18709196885116624989039055026797996927559030502232760834528495393572592143009935213428075209809231851778141819408377040240289132657158213908646366723555983360 : Int) = (-4932704670641771961250290893267002157614343982276086370650115759471336412558285696534048391519231781758198300006521463050219087775887304162075399281266386813 : Int) * 282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 * 340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) = N3.frac (-4932704670641771961250290893267002157614343982276086370650115759471336412558285696534048391519231781758198300006521463050219087775887304162075399281266386813) (18709196885116624989039055026797996927559030502232760834528495393572592143009935213428075209809231851778141819408377040240289132657158213908646366723555983360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18709196885116624989039055026797996927559030502232760834528495393572592143009935213428075209809231851778141819408377040240289132657158213908646366723555983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1784248054992353915122895720176505749469664621566082080319261111600169386197083970396811982136653123071493322316014961265591538682666608229508053467136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4932704670641771961250290893267002157614343982276086370650115759471336412558285696534048391519231781758198300006521463050219087775887304162075399281266386813 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18709196885116624989039055026797996927559030502232760834528495393572592143009935213428075209809231851778141819408377040240289132657158213908646366723555983360) * (1784248054992353915122895720176505749469664621566082080319261111600169386197083970396811982136653123071493322316014961265591538682666608229508053467136000000000000000000000 : Int) = (2003073641994211891255380179724613727885575847888266632051101590501095133475459052557332144839414408069319793805452076911949998565131917785421814448937518848088327866561299 : Int) * 18709196885116624989039055026797996927559030502232760834528495393572592143009935213428075209809231851778141819408377040240289132657158213908646366723555983360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) + ((q11EdgeS004G038082P00LogK : Rat) * L2.lo)) = N3.frac (2003073641994211891255380179724613727885575847888266632051101590501095133475459052557332144839414408069319793805452076911949998565131917785421814448937518848088327866561299) (1784248054992353915122895720176505749469664621566082080319261111600169386197083970396811982136653123071493322316014961265591538682666608229508053467136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-74355965163179103193139817503427190187537138354794861486701205549895950217135307585414880155365414461227397576881106156568262458920264 : Int) * 340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152 + (2331712889269683512867996753010870917467711028635452872832444411619296499782775388333977542127401155089354406864013446915213547706855514082472939 : Int) * 282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405) * (6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120 : Int) = (-1644234890128427847810208568950507504927716060451546052500071981153255842426721027185981032934164750708061390982230826098392536205071271304773764244064787841 : Int) * 282023856027035099364336523096723377363139225596227253614614547027756420425197304704050321369860447882611535644744388814435808283773405 * 340167216093029545255255545941781762319255100040595651536881734428592584418362458425965003814713306395966214898334128004368893321039240252884479394973745152 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) = N3.frac (-1644234890128427847810208568950507504927716060451546052500071981153255842426721027185981032934164750708061390982230826098392536205071271304773764244064787841) (6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844690302218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1644234890128427847810208568950507504927716060451546052500071981153255842426721027185981032934164750708061390982230826098392536205071271304773764244064787841 : Int) * 844690302218 + (1 : Int) * 6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120) * (6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120 : Int) = (-1644234890121044788071828815846574944132660666619723730581104745159298251465166328031815706683185745213071124810864858904996632666861686486365336590276976001 : Int) * 6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120 * 844690302218 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) + ((q11EdgeS004G038082P00LogUp - q11EdgeS004G038082P00LogDown) / q11EdgeS004G038082P00LogDown)) = N3.frac (-1644234890121044788071828815846574944132660666619723730581104745159298251465166328031815706683185745213071124810864858904996632666861686486365336590276976001) (6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (594749351664117971707631906725501916489888207188694026773087037200056462065694656798937327378884374357164440772004987088530512894222202743169351155712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1644234890121044788071828815846574944132660666619723730581104745159298251465166328031815706683185745213071124810864858904996632666861686486365336590276976001 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120) * (594749351664117971707631906725501916489888207188694026773087037200056462065694656798937327378884374357164440772004987088530512894222202743169351155712000000000000000000000 : Int) = (667691214006928281082224468003803132963431545741506636697708085333845471910587095202424289920394657138277428852303902945169903131117396577870833487569200289228692294550607 : Int) * 6236398961705541663013018342265998975853010167410920278176165131190864047669978404476025069936410617259380606469459013413429710885719404636215455574518661120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) + ((q11EdgeS004G038082P00LogUp - q11EdgeS004G038082P00LogDown) / q11EdgeS004G038082P00LogDown)) + ((q11EdgeS004G038082P00LogK : Rat) * L2.hi)) = N3.frac (667691214006928281082224468003803132963431545741506636697708085333845471910587095202424289920394657138277428852303902945169903131117396577870833487569200289228692294550607) (594749351664117971707631906725501916489888207188694026773087037200056462065694656798937327378884374357164440772004987088530512894222202743169351155712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1784248054992353915122895720176505749469664621566082080319261111600169386197083970396811982136653123071493322316014961265591538682666608229508053467136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1234359064874 : Int) * 1784248054992353915122895720176505749469664621566082080319261111600169386197083970396811982136653123071493322316014961265591538682666608229508053467136000000000000000000000 ≤ (2003073641994211891255380179724613727885575847888266632051101590501095133475459052557332144839414408069319793805452076911949998565131917785421814448937518848088327866561299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641281433308233582649060220045279476029246718800258300382852391998838261483065155276392464285183951397591047029187107885906913540870636784741331399413838388795183175041024 rfl
  have hInt115 : (2003073641994211891255380179724613727885575847888266632051101590501095133475459052557332144839414408069319793805452076911949998565131917785421814448937518848088327866561299 : Int) * 1099511627776 < ((1234359064874 : Int)+1) * 1784248054992353915122895720176505749469664621566082080319261111600169386197083970396811982136653123071493322316014961265591538682666608229508053467136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142966621684120332473835500131226273440417902765823779936408719601331124714018815120419517851469171673902275286827853379684625141795971444766722067722161611204816824958975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) + ((q11EdgeS004G038082P00LogK : Rat) * L2.lo))) = N3.frac (1234359064874) 1099511627776 := root129_rdn_cert (1234359064874 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (594749351664117971707631906725501916489888207188694026773087037200056462065694656798937327378884374357164440772004987088530512894222202743169351155712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1234359064891 : Int)-1) * 594749351664117971707631906725501916489888207188694026773087037200056462065694656798937327378884374357164440772004987088530512894222202743169351155712000000000000000000000 < (667691214006928281082224468003803132963431545741506636697708085333845471910587095202424289920394657138277428852303902945169903131117396577870833487569200289228692294550607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436860750730294851858964528909902974916828374247734697050408835443887459231251062658567867498639730784826262066633128234922207151578940718357369300729464305166356978860031 rfl
  have hInt119 : (667691214006928281082224468003803132963431545741506636697708085333845471910587095202424289920394657138277428852303902945169903131117396577870833487569200289228692294550607 : Int) * 1099511627776 ≤ (1234359064891 : Int) * 594749351664117971707631906725501916489888207188694026773087037200056462065694656798937327378884374357164440772004987088530512894222202743169351155712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157888600933823119848667377815598941573059832940959329722678201756169002834443594140369459880244643572338178705371858853608305742643262024811981854982535694833643021139968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) + ((q11EdgeS004G038082P00LogUp - q11EdgeS004G038082P00LogDown) / q11EdgeS004G038082P00LogDown)) + ((q11EdgeS004G038082P00LogK : Rat) * L2.hi))) = N3.frac (1234359064891) 1099511627776 := root129_rup_cert (1234359064891 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082P00LogPositive.lo = N3.frac (617179532437) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G038082P00LogPositive.hi = N3.frac (1234359064891) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1234359064874 : Int) * 549755813888 = (617179532437 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) + ((q11EdgeS004G038082P00LogK : Rat) * L2.lo))) = q11EdgeS004G038082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1234359064891 : Int) * 1099511627776 = (1234359064891 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082P00LogY * q11EdgeS004G038082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P00LogY) * q11EdgeS004G038082P00LogP6) / ((1 : Rat) - (q11EdgeS004G038082P00LogY ^ 2))))) + ((q11EdgeS004G038082P00LogUp - q11EdgeS004G038082P00LogDown) / q11EdgeS004G038082P00LogDown)) + ((q11EdgeS004G038082P00LogK : Rat) * L2.hi))) = q11EdgeS004G038082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082P00LogValue : QI := ⟨((617179532437 : Rat) / 549755813888), ((1234359064891 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P00LogValue_exact : logI q11EdgeS004G038082P00LogArgument = q11EdgeS004G038082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P00LogArgument q11EdgeS004G038082P00LogK q11EdgeS004G038082P00LogPositive q11EdgeS004G038082P00LogValue q11EdgeS004G038082P00LogK_exact q11EdgeS004G038082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P00LogArgument = N3.frac (245068612657666685886352308684520997697361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (245068612657666685886352308684520997697361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245068612657666685886352308684520997697360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P00LogPositive.lo = N3.frac (617179532437) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G038082P00LogPositive.hi = N3.frac (1234359064891) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G038082P00LogValue.lo = N3.frac (617179532437) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G038082P00LogValue.hi = N3.frac (1234359064891) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (617179532437 : Int) * 549755813888 = (617179532437 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G038082P00LogPositive.lo = q11EdgeS004G038082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1234359064891 : Int) * 1099511627776 = (1234359064891 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G038082P00LogPositive.hi = q11EdgeS004G038082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P00AtanMagnitude : Rat := ((398303437432937562231 : Rat) / 293977863770000000000)
def q11EdgeS004G038082P00AtanReduced : Rat := ((293977863770000000000 : Rat) / 398303437432937562231)
def q11EdgeS004G038082P00AtanRatio : Rat := ((-18998857218812686693 : Rat) / 2475147341041750248924)
def q11EdgeS004G038082P00AtanDown : Rat := ((-4219842609 : Rat) / 549755813888)
def q11EdgeS004G038082P00AtanUp : Rat := ((-8439685217 : Rat) / 1099511627776)
def q11EdgeS004G038082P00AtanIndex : Nat := 3
theorem q11EdgeS004G038082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P00AtanArgument = q11EdgeS004G038082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P00AtanArgument = N3.frac (398303437432937562231) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (398303437432937562231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398303437432937562231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P00AtanMagnitude = N3.frac (398303437432937562231) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (398303437432937562231 : Int) * 293977863770000000000 = (398303437432937562231 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P00AtanArgument = q11EdgeS004G038082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P00AtanMagnitude = q11EdgeS004G038082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P00AtanMagnitude = N3.frac (398303437432937562231) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (1 : Int) * 293977863770000000000 < (398303437432937562231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104325573662937562230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (398303437432937562231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (398303437432937562231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293977863770000000000 * (398303437432937562231 : Int) = (293977863770000000000 : Int) * 1 * (398303437432937562231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082P00AtanMagnitude) = N3.frac (293977863770000000000) (398303437432937562231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082P00AtanReduced = N3.frac (293977863770000000000) (398303437432937562231) := rfl
  have hInt14 : (398303437432937562231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (398303437432937562231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293977863770000000000 : Int) * 398303437432937562231 = (293977863770000000000 : Int) * 398303437432937562231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082P00AtanMagnitude) = q11EdgeS004G038082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082P00AtanIndex_exact : atIdx q11EdgeS004G038082P00AtanReduced = q11EdgeS004G038082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P00AtanReduced = N3.frac (293977863770000000000) (398303437432937562231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (398303437432937562231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398303437432937562230 rfl
  have hInt12 : (1 : Int) * 398303437432937562231 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1953519472727062437769 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (398303437432937562231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398303437432937562230 rfl
  have hInt24 : (3 : Int) * 398303437432937562231 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1156912597861187313307 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (398303437432937562231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398303437432937562230 rfl
  have hInt36 : (5 : Int) * 398303437432937562231 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360305722995312188845 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G038082P00AtanIndex]
theorem q11EdgeS004G038082P00AtanRatio_exact : (q11EdgeS004G038082P00AtanReduced - (q11EdgeS004G038082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P00AtanReduced * ((q11EdgeS004G038082P00AtanIndex : Rat) / 4)) = q11EdgeS004G038082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P00AtanReduced = N3.frac (293977863770000000000) (398303437432937562231) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G038082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (398303437432937562231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1593213749731750248924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293977863770000000000 : Int) * 4 - (3 : Int) * 398303437432937562231) * (1593213749731750248924 : Int) = (-18998857218812686693 : Int) * 398303437432937562231 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082P00AtanReduced - ((q11EdgeS004G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-18998857218812686693) (1593213749731750248924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (398303437432937562231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132767812477645854077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293977863770000000000 : Int) * (3 : Int) * (132767812477645854077 : Int) = (73494465942500000000 : Int) * 398303437432937562231 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082P00AtanReduced * ((q11EdgeS004G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (73494465942500000000) (132767812477645854077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (132767812477645854077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132767812477645854077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 132767812477645854077 + (73494465942500000000 : Int) * 1) * (132767812477645854077 : Int) = (206262278420145854077 : Int) * 1 * 132767812477645854077 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P00AtanReduced * ((q11EdgeS004G038082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (206262278420145854077) (132767812477645854077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1593213749731750248924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (132767812477645854077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2475147341041750248924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206262278420145854077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-18998857218812686693 : Int) * 132767812477645854077 * (2475147341041750248924 : Int) = (-18998857218812686693 : Int) * 1593213749731750248924 * (206262278420145854077 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P00AtanReduced - ((q11EdgeS004G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P00AtanReduced * ((q11EdgeS004G038082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-18998857218812686693) (2475147341041750248924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P00AtanRatio = N3.frac (-18998857218812686693) (2475147341041750248924) := rfl
  have hInt35 : (2475147341041750248924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2475147341041750248924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-18998857218812686693 : Int) * 2475147341041750248924 = (-18998857218812686693 : Int) * 2475147341041750248924 := rfl
  have hBridge38 : ((q11EdgeS004G038082P00AtanReduced - ((q11EdgeS004G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P00AtanReduced * ((q11EdgeS004G038082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P00AtanDown_exact : rdn q11EdgeS004G038082P00AtanRatio = q11EdgeS004G038082P00AtanDown := by
  have hBridge1 : q11EdgeS004G038082P00AtanRatio = N3.frac (-18998857218812686693) (2475147341041750248924) := rfl
  have hInt2 : 0 < (2475147341041750248924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-8439685218 : Int) * 2475147341041750248924 ≤ (-18998857218812686693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21518940831378820664 rfl
  have hInt4 : (-18998857218812686693 : Int) * 1099511627776 < ((-8439685218 : Int)+1) * 2475147341041750248924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2453628400210371428259 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P00AtanRatio) = N3.frac (-8439685218) 1099511627776 := root129_rdn_cert (-8439685218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-8439685218 : Int) * 549755813888 = (-4219842609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P00AtanRatio) = q11EdgeS004G038082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P00AtanUp_exact : rup q11EdgeS004G038082P00AtanRatio = q11EdgeS004G038082P00AtanUp := by
  have hBridge1 : q11EdgeS004G038082P00AtanRatio = N3.frac (-18998857218812686693) (2475147341041750248924) := rfl
  have hInt2 : 0 < (2475147341041750248924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-8439685217 : Int)-1) * 2475147341041750248924 < (-18998857218812686693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21518940831378820663 rfl
  have hInt4 : (-18998857218812686693 : Int) * 1099511627776 ≤ (-8439685217 : Int) * 2475147341041750248924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2453628400210371428260 rfl
  have hBridge5 : (rup q11EdgeS004G038082P00AtanRatio) = N3.frac (-8439685217) 1099511627776 := root129_rup_cert (-8439685217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P00AtanUp = N3.frac (-8439685217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-8439685217 : Int) * 1099511627776 = (-8439685217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P00AtanRatio) = q11EdgeS004G038082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P00AtanH0 : Rat := ((970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G038082P00AtanH1 : Rat := ((3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G038082P00AtanH2 : Rat := ((2125648417752155172240429586062870644146936423611560923522895076408607613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G038082P00AtanH3 : Rat := ((1004736333106621849481103650009096685927788117831 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G038082P00AtanH4 : Rat := ((3324385740295427643100055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G038082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P00AtanP1 : Rat := ((17807071644731926881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G038082P00AtanP2 : Rat := ((317091800560615811552808641687130388161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G038082P00AtanP3 : Rat := ((5646476410539933133655071954334186850652364329531000055841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G038082P00AtanP4 : Rat := ((100547209982773353901771862659268674513415775567217740752317968736286528961921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G038082P00AtanP5 : Rat := ((1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G038082P00AtanP6 : Rat := ((31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G038082P00AtanH6_exact : hsum (-q11EdgeS004G038082P00AtanDown ^ 2) 6 0 = q11EdgeS004G038082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge8 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (-17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P00AtanH5_exact : hsum (-q11EdgeS004G038082P00AtanDown ^ 2) 5 1 = q11EdgeS004G038082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge8 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (-17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17807071644731926881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH6)) = q11EdgeS004G038082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P00AtanDown ^ 2) 5 0 q11EdgeS004G038082P00AtanH6 q11EdgeS004G038082P00AtanH5 q11EdgeS004G038082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_05fce2c07069a131 : q11EdgeS004G038082P00AtanH4 = N3.frac (3324385740295427643100055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanH4_exact : hsum (-q11EdgeS004G038082P00AtanDown ^ 2) 4 2 = q11EdgeS004G038082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge8 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (-17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P00AtanH4 = N3.frac (3324385740295427643100055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_05fce2c07069a131
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17807071644731926881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-17807071644731926881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH5) = N3.frac (-17807071644731926881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-17807071644731926881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324385740295427643100055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH5)) = N3.frac (3324385740295427643100055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324385740295427643100055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324385740295427643100055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH5)) = q11EdgeS004G038082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P00AtanDown ^ 2) 4 1 q11EdgeS004G038082P00AtanH5 q11EdgeS004G038082P00AtanH4 q11EdgeS004G038082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a35bbb7f9f95ed87 : q11EdgeS004G038082P00AtanH3 = N3.frac (1004736333106621849481103650009096685927788117831) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanH3_exact : hsum (-q11EdgeS004G038082P00AtanDown ^ 2) 3 3 = q11EdgeS004G038082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge8 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (-17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P00AtanH3 = N3.frac (1004736333106621849481103650009096685927788117831) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a35bbb7f9f95ed87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P00AtanH4 = N3.frac (3324385740295427643100055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_05fce2c07069a131
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17807071644731926881 : Int) * (3324385740295427643100055 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-6577508339129540561381783335412869380786495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH4) = N3.frac (-6577508339129540561381783335412869380786495) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-6577508339129540561381783335412869380786495 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004736333106621849481103650009096685927788117831 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH4)) = N3.frac (1004736333106621849481103650009096685927788117831) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004736333106621849481103650009096685927788117831 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004736333106621849481103650009096685927788117831 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH4)) = q11EdgeS004G038082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P00AtanDown ^ 2) 3 2 q11EdgeS004G038082P00AtanH4 q11EdgeS004G038082P00AtanH3 q11EdgeS004G038082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_608db5534792695e : q11EdgeS004G038082P00AtanH2 = N3.frac (2125648417752155172240429586062870644146936423611560923522895076408607613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanH2_exact : hsum (-q11EdgeS004G038082P00AtanDown ^ 2) 2 4 = q11EdgeS004G038082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge8 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (-17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P00AtanH2 = N3.frac (2125648417752155172240429586062870644146936423611560923522895076408607613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_608db5534792695e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P00AtanH3 = N3.frac (1004736333106621849481103650009096685927788117831) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a35bbb7f9f95ed87
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17807071644731926881 : Int) * (1004736333106621849481103650009096685927788117831 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-17891411867694857895043903690639041601027963383627093432476904315111 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH3) = N3.frac (-17891411867694857895043903690639041601027963383627093432476904315111) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-17891411867694857895043903690639041601027963383627093432476904315111 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125648417752155172240429586062870644146936423611560923522895076408607613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH3)) = N3.frac (2125648417752155172240429586062870644146936423611560923522895076408607613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125648417752155172240429586062870644146936423611560923522895076408607613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125648417752155172240429586062870644146936423611560923522895076408607613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH3)) = q11EdgeS004G038082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P00AtanDown ^ 2) 2 3 q11EdgeS004G038082P00AtanH3 q11EdgeS004G038082P00AtanH2 q11EdgeS004G038082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a4660790defe35e : q11EdgeS004G038082P00AtanH1 = N3.frac (3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanH1_exact : hsum (-q11EdgeS004G038082P00AtanDown ^ 2) 1 5 = q11EdgeS004G038082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge8 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (-17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P00AtanH1 = N3.frac (3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a4660790defe35e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P00AtanH2 = N3.frac (2125648417752155172240429586062870644146936423611560923522895076408607613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_608db5534792695e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17807071644731926881 : Int) * (2125648417752155172240429586062870644146936423611560923522895076408607613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-37851573666423687803998409598604756857656044138841126674082302042198522108340834623735945053 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH2) = N3.frac (-37851573666423687803998409598604756857656044138841126674082302042198522108340834623735945053) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-37851573666423687803998409598604756857656044138841126674082302042198522108340834623735945053 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH2)) = N3.frac (3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH2)) = q11EdgeS004G038082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P00AtanDown ^ 2) 1 4 q11EdgeS004G038082P00AtanH2 q11EdgeS004G038082P00AtanH1 q11EdgeS004G038082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7bf0c6ad4517a89a : q11EdgeS004G038082P00AtanH0 = N3.frac (970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanH0_exact : hsum (-q11EdgeS004G038082P00AtanDown ^ 2) 0 6 = q11EdgeS004G038082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge8 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (-17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P00AtanH0 = N3.frac (970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bf0c6ad4517a89a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P00AtanH1 = N3.frac (3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a4660790defe35e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17807071644731926881 : Int) * (3212210698519431907538476117565257170581150629943018306423145796107758538908466429679099118221801 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-19066688682169970687133129008681339498015268792725801719348627055964822671783078972916332301973688379400259024044227 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH1) = N3.frac (-19066688682169970687133129008681339498015268792725801719348627055964822671783078972916332301973688379400259024044227) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-19066688682169970687133129008681339498015268792725801719348627055964822671783078972916332301973688379400259024044227 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH1)) = N3.frac (970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P00AtanDown ^ 2)) * q11EdgeS004G038082P00AtanH1)) = q11EdgeS004G038082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P00AtanDown ^ 2) 0 5 q11EdgeS004G038082P00AtanH1 q11EdgeS004G038082P00AtanH0 q11EdgeS004G038082P00AtanH1_exact hBridge33
theorem q11EdgeS004G038082P00AtanP0_exact : (q11EdgeS004G038082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f05feb5d90e6fca9 : q11EdgeS004G038082P00AtanP1 = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanP1_exact : (q11EdgeS004G038082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P00AtanP1 = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f05feb5d90e6fca9
  have hBridge2 : q11EdgeS004G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge10 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17807071644731926881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P00AtanP0 * (q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17807071644731926881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (17807071644731926881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P00AtanP0 * (q11EdgeS004G038082P00AtanDown ^ 2)) = q11EdgeS004G038082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00AtanDown ^ 2) 0 q11EdgeS004G038082P00AtanP0 q11EdgeS004G038082P00AtanP1 q11EdgeS004G038082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b8492fd84416fcf0 : q11EdgeS004G038082P00AtanP2 = N3.frac (317091800560615811552808641687130388161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanP2_exact : (q11EdgeS004G038082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P00AtanP2 = N3.frac (317091800560615811552808641687130388161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b8492fd84416fcf0
  have hBridge2 : q11EdgeS004G038082P00AtanP1 = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f05feb5d90e6fca9
  have hBridge3 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge10 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17807071644731926881 : Int) * (17807071644731926881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (317091800560615811552808641687130388161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P00AtanP1 * (q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (317091800560615811552808641687130388161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (317091800560615811552808641687130388161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (317091800560615811552808641687130388161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P00AtanP1 * (q11EdgeS004G038082P00AtanDown ^ 2)) = q11EdgeS004G038082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00AtanDown ^ 2) 1 q11EdgeS004G038082P00AtanP1 q11EdgeS004G038082P00AtanP2 q11EdgeS004G038082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f764d877c3003d5 : q11EdgeS004G038082P00AtanP3 = N3.frac (5646476410539933133655071954334186850652364329531000055841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanP3_exact : (q11EdgeS004G038082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P00AtanP3 = N3.frac (5646476410539933133655071954334186850652364329531000055841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f764d877c3003d5
  have hBridge2 : q11EdgeS004G038082P00AtanP2 = N3.frac (317091800560615811552808641687130388161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b8492fd84416fcf0
  have hBridge3 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge10 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (317091800560615811552808641687130388161 : Int) * (17807071644731926881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5646476410539933133655071954334186850652364329531000055841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P00AtanP2 * (q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (5646476410539933133655071954334186850652364329531000055841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5646476410539933133655071954334186850652364329531000055841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5646476410539933133655071954334186850652364329531000055841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P00AtanP2 * (q11EdgeS004G038082P00AtanDown ^ 2)) = q11EdgeS004G038082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00AtanDown ^ 2) 2 q11EdgeS004G038082P00AtanP2 q11EdgeS004G038082P00AtanP3 q11EdgeS004G038082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87c4aeddcb36d7c7 : q11EdgeS004G038082P00AtanP4 = N3.frac (100547209982773353901771862659268674513415775567217740752317968736286528961921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanP4_exact : (q11EdgeS004G038082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P00AtanP4 = N3.frac (100547209982773353901771862659268674513415775567217740752317968736286528961921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_87c4aeddcb36d7c7
  have hBridge2 : q11EdgeS004G038082P00AtanP3 = N3.frac (5646476410539933133655071954334186850652364329531000055841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f764d877c3003d5
  have hBridge3 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge10 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5646476410539933133655071954334186850652364329531000055841 : Int) * (17807071644731926881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (100547209982773353901771862659268674513415775567217740752317968736286528961921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P00AtanP3 * (q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (100547209982773353901771862659268674513415775567217740752317968736286528961921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100547209982773353901771862659268674513415775567217740752317968736286528961921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (100547209982773353901771862659268674513415775567217740752317968736286528961921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P00AtanP3 * (q11EdgeS004G038082P00AtanDown ^ 2)) = q11EdgeS004G038082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00AtanDown ^ 2) 3 q11EdgeS004G038082P00AtanP3 q11EdgeS004G038082P00AtanP4 q11EdgeS004G038082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d79ef68e9a858416 : q11EdgeS004G038082P00AtanP5 = N3.frac (1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanP5_exact : (q11EdgeS004G038082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P00AtanP5 = N3.frac (1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d79ef68e9a858416
  have hBridge2 : q11EdgeS004G038082P00AtanP4 = N3.frac (100547209982773353901771862659268674513415775567217740752317968736286528961921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_87c4aeddcb36d7c7
  have hBridge3 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge10 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100547209982773353901771862659268674513415775567217740752317968736286528961921 : Int) * (17807071644731926881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P00AtanP4 * (q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P00AtanP4 * (q11EdgeS004G038082P00AtanDown ^ 2)) = q11EdgeS004G038082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00AtanDown ^ 2) 4 q11EdgeS004G038082P00AtanP4 q11EdgeS004G038082P00AtanP5 q11EdgeS004G038082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4be5a88263ff74f : q11EdgeS004G038082P00AtanP6 = N3.frac (31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanP6_exact : (q11EdgeS004G038082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P00AtanP6 = N3.frac (31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a4be5a88263ff74f
  have hBridge2 : q11EdgeS004G038082P00AtanP5 = N3.frac (1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d79ef68e9a858416
  have hBridge3 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4219842609 : Int) * (-4219842609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17807071644731926881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P00AtanDown ^ 2) = (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanDown) := pow_two q11EdgeS004G038082P00AtanDown
  have hBridge10 : (q11EdgeS004G038082P00AtanDown ^ 2) = N3.frac (17807071644731926881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1790451371841150324538961861568158707515070441362879648591454215192317048114413905533539005298401 : Int) * (17807071644731926881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P00AtanP5 * (q11EdgeS004G038082P00AtanDown ^ 2)) = N3.frac (31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P00AtanP5 * (q11EdgeS004G038082P00AtanDown ^ 2)) = q11EdgeS004G038082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P00AtanDown ^ 2) 5 q11EdgeS004G038082P00AtanP5 q11EdgeS004G038082P00AtanP6 q11EdgeS004G038082P00AtanP5_exact hBridge19
def q11EdgeS004G038082P00AtanSeries : QI := ⟨((-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689 : Rat) / (5005 * 2 ^ 507)), ((-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G038082P00AtanShifted : QI := ⟨((127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103 : Rat) / (477313995361328125 * 2 ^ 507)), ((127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G038082P00AtanPositive : QI := ⟨((186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103 : Rat) / (477313995361328125 * 2 ^ 507)), ((186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G038082P00AtanValue : QI := ⟨((1028011394045 : Rat) / 1099511627776), ((1028011394047 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f61a425b7463e400 : q11EdgeS004G038082P00AtanSeries.lo = N3.frac (-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c1fabebbeaeea87 : q11EdgeS004G038082P00AtanSeries.hi = N3.frac (-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanSeries_exact : atser q11EdgeS004G038082P00AtanRatio = q11EdgeS004G038082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P00AtanRatio q11EdgeS004G038082P00AtanDown q11EdgeS004G038082P00AtanUp q11EdgeS004G038082P00AtanH0 q11EdgeS004G038082P00AtanP6 q11EdgeS004G038082P00AtanSeries
    q11EdgeS004G038082P00AtanDown_exact q11EdgeS004G038082P00AtanUp_exact q11EdgeS004G038082P00AtanH0_exact q11EdgeS004G038082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P00AtanDown = N3.frac (-4219842609) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082P00AtanUp = N3.frac (-8439685217) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P00AtanH0 = N3.frac (970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bf0c6ad4517a89a
  have hBridge7 : q11EdgeS004G038082P00AtanP6 = N3.frac (31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a4be5a88263ff74f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4219842609 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4219842608 rfl
  have hBridge11 : q11EdgeS004G038082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-4219842609 : Int) * (970846365990477797819868414938529962817666760355475880096526600853558619627019486386274604188062347701095913422135902013 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-4096818861999426699508768044130900852921175893311029105303097983183782432381320516326097007527395343977657731454504083103106271917 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanH0) = N3.frac (-4096818861999426699508768044130900852921175893311029105303097983183782432381320516326097007527395343977657731454504083103106271917) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G038082P00AtanDown) = N3.frac (4219842609) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4219842609) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4219842609 : Int) * (31882695854783927504613009522819752412198836730759995673259594786447302041115978957095087013237314050681145118217281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (134539958457804893772333021640117549055827182616695290694676479997924580886193877913897231043021364859778681642765624483926129 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G038082P00AtanDown) * q11EdgeS004G038082P00AtanP6) = N3.frac (134539958457804893772333021640117549055827182616695290694676479997924580886193877913897231043021364859778681642765624483926129) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (134539958457804893772333021640117549055827182616695290694676479997924580886193877913897231043021364859778681642765624483926129 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (134539958457804893772333021640117549055827182616695290694676479997924580886193877913897231043021364859778681642765624483926129 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G038082P00AtanDown) * q11EdgeS004G038082P00AtanP6) / (13 : Rat)) = N3.frac (134539958457804893772333021640117549055827182616695290694676479997924580886193877913897231043021364859778681642765624483926129) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-4096818861999426699508768044130900852921175893311029105303097983183782432381320516326097007527395343977657731454504083103106271917 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (134539958457804893772333021640117549055827182616695290694676479997924580886193877913897231043021364859778681642765624483926129 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanH0) - (((-q11EdgeS004G038082P00AtanDown) * q11EdgeS004G038082P00AtanP6) / (13 : Rat))) = N3.frac (-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-4096818861999426699508768044130900852921175893311029105303097983183782432381320516326097007527395343977657731454504083103106271917 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (134539958457804893772333021640117549055827182616695290694676479997924580886193877913897231043021364859778681642765624483926129 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-16096437826804820212992897967678806965868835497436905056016781092400004630635075641372757743550419722351012077766924516819568455825362004288933487703033359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanH0) + (((-q11EdgeS004G038082P00AtanDown) * q11EdgeS004G038082P00AtanP6) / (13 : Rat))) = N3.frac (-16096437826804820212992897967678806965868835497436905056016781092400004630635075641372757743550419722351012077766924516819568455825362004288933487703033359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-8439685217 : Int) * 549755813888 - (-4219842609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G038082P00AtanUp - q11EdgeS004G038082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-16096437826804820212992897967678806965868835497436905056016781092400004630635075641372757743550419722351012077766924516819568455825362004288933487703033359 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanH0) + (((-q11EdgeS004G038082P00AtanDown) * q11EdgeS004G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P00AtanUp - q11EdgeS004G038082P00AtanDown)) = N3.frac (-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G038082P00AtanSeries.lo = N3.frac (-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f61a425b7463e400
  have hBridge53 : q11EdgeS004G038082P00AtanSeries.hi = N3.frac (-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c1fabebbeaeea87
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanH0) - (((-q11EdgeS004G038082P00AtanDown) * q11EdgeS004G038082P00AtanP6) / (13 : Rat))) = q11EdgeS004G038082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G038082P00AtanDown * q11EdgeS004G038082P00AtanH0) + (((-q11EdgeS004G038082P00AtanDown) * q11EdgeS004G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P00AtanUp - q11EdgeS004G038082P00AtanDown)) = q11EdgeS004G038082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_225ba7bbb999c2da : q11EdgeS004G038082P00AtanShifted.lo = N3.frac (127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_823cbf5d05fba333 : q11EdgeS004G038082P00AtanShifted.hi = N3.frac (127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanShifted_exact : atanS q11EdgeS004G038082P00AtanReduced = q11EdgeS004G038082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P00AtanReduced q11EdgeS004G038082P00AtanRatio q11EdgeS004G038082P00AtanIndex q11EdgeS004G038082P00AtanSeries q11EdgeS004G038082P00AtanShifted
    q11EdgeS004G038082P00AtanIndex_exact q11EdgeS004G038082P00AtanRatio_exact q11EdgeS004G038082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P00AtanSeries.lo = N3.frac (-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f61a425b7463e400
  have hBridge9 : q11EdgeS004G038082P00AtanSeries.hi = N3.frac (-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c1fabebbeaeea87
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-16096437826804820212992898071274574978378603702133331718907293865386935245490449476273647341952347004720298071467792419946019397854946869218464340326152689 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G038082P00AtanSeries.lo) = N3.frac (127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-16096437824897550743470004764790025943515954960294359437848057873399750653227240490885339905574085244099940628102015606875398515933794973249524568274568719 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G038082P00AtanSeries.hi) = N3.frac (127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P00AtanShifted.lo = N3.frac (127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_225ba7bbb999c2da
  have hBridge21 : q11EdgeS004G038082P00AtanShifted.hi = N3.frac (127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_823cbf5d05fba333
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G038082P00AtanSeries.lo) = q11EdgeS004G038082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G038082P00AtanSeries.hi) = q11EdgeS004G038082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dc4b631b4af96660 : q11EdgeS004G038082P00AtanPositive.lo = N3.frac (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_622f7655eeb9af64 : q11EdgeS004G038082P00AtanPositive.hi = N3.frac (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P00AtanPositive_exact : atanP q11EdgeS004G038082P00AtanMagnitude = q11EdgeS004G038082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P00AtanMagnitude q11EdgeS004G038082P00AtanReduced q11EdgeS004G038082P00AtanShifted q11EdgeS004G038082P00AtanPositive
    q11EdgeS004G038082P00AtanReduced_exact q11EdgeS004G038082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P00AtanMagnitude = N3.frac (398303437432937562231) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (1 : Int) * 293977863770000000000 < (398303437432937562231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104325573662937562230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082P00AtanShifted.lo = N3.frac (127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_225ba7bbb999c2da
  have hBridge24 : q11EdgeS004G038082P00AtanShifted.hi = N3.frac (127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_823cbf5d05fba333
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (127159804204039475762758071606350848213264579479738877904365380930937296465208030051537609228592671629354382831107649598444426025922124566475189291828623332149106503011617 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082P00AtanShifted.hi) = N3.frac (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (127159804203857584371803104272983773879838304360985959145788481826593480316545674173904951739606946944881271144848051433665929767449621669225940337505318203269017278395103 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082P00AtanShifted.lo) = N3.frac (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082P00AtanPositive.lo = N3.frac (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc4b631b4af96660
  have hBridge46 : q11EdgeS004G038082P00AtanPositive.hi = N3.frac (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_622f7655eeb9af64
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082P00AtanShifted.hi) = q11EdgeS004G038082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082P00AtanShifted.lo) = q11EdgeS004G038082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082P00AtanValue_exact : atanI q11EdgeS004G038082P00AtanArgument = q11EdgeS004G038082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P00AtanArgument q11EdgeS004G038082P00AtanMagnitude q11EdgeS004G038082P00AtanPositive q11EdgeS004G038082P00AtanValue
    q11EdgeS004G038082P00AtanMagnitude_exact q11EdgeS004G038082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P00AtanArgument = N3.frac (398303437432937562231) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (398303437432937562231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398303437432937562231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P00AtanPositive.lo = N3.frac (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc4b631b4af96660
  have hBridge10 : q11EdgeS004G038082P00AtanPositive.hi = N3.frac (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_622f7655eeb9af64
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1028011394045 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14232288357951616169186878232231011866045483565805087207205439317363257898756852624474066686099328124832132888394686795612774272827856064334887146177455275377314578300928 rfl
  have hInt13 : (186986422174819260809140916944340862628334715414086080834346944463385310335257215887706720574194428949620726028455245019749872143833356328260918726544517728824810051515103 : Int) * 1099511627776 < ((1028011394045 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185759410769492110142043766697238394345432707845883624601435592144076557176992612062913223500560221515551019626967107093561204841090068645527286689086544724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P00AtanPositive.lo) = N3.frac (1028011394045) 1099511627776 := root129_rdn_cert (1028011394045 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1028011394047 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14232289677310818927812624522576760743872637225960628557101968199962826477048289281426308859403953595926532957463361773525661273533179513990425811211682920703299642458111 rfl
  have hInt17 : (186986422175001152201095842773345155593317143757486346623981234524787570042962776922646577138558900957530774165648140932730284164882668194956037576437412481254210145307937 : Int) * 1099511627776 ≤ (1028011394047 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185759409450132907383418020406892645467605554185728083251539063261476988598701175405960981327255596044456619557898432115648317840384745195871748024052317079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS004G038082P00AtanPositive.hi) = N3.frac (1028011394047) 1099511627776 := root129_rup_cert (1028011394047 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P00AtanValue.lo = N3.frac (1028011394045) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082P00AtanValue.hi = N3.frac (1028011394047) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1028011394045 : Int) * 1099511627776 = (1028011394045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P00AtanPositive.lo) = q11EdgeS004G038082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1028011394047 : Int) * 1099511627776 = (1028011394047 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P00AtanPositive.hi) = q11EdgeS004G038082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P00 : EV := ⟨⟨((389865373795 : Rat) / 1099511627776), ((194932686905 : Rat) / 549755813888)⟩, ⟨((617179532437 : Rat) / 1099511627776), ((1234359064891 : Rat) / 2199023255552)⟩, ⟨((1028011394045 : Rat) / 1099511627776), ((1028011394047 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082P00AtU_exact : edge q11EdgeS004G038082P00U q11EdgeS004G038082Y = q11EdgeS004G038082P00 := by
  refine q11Edge082_exact q11EdgeS004G038082P00U q11EdgeS004G038082Y q11EdgeS004G038082P00LogArgument q11EdgeS004G038082P00AtanArgument q11EdgeS004G038082P00LogValue q11EdgeS004G038082P00AtanValue q11EdgeS004G038082P00
    q11EdgeS004G038082P00LogArgument_exact q11EdgeS004G038082P00AtanArgument_exact q11EdgeS004G038082P00LogValue_exact q11EdgeS004G038082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P00U = N3.frac (398303437432937562231) (282400206314498845000) := rfl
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
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (398303437432937562231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398303437432937562231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P00LogValue.lo = N3.frac (617179532437) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G038082P00LogValue.hi = N3.frac (1234359064891) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (617179532437 : Int) * (1099511627776 : Int) = (617179532437 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.lo) = N3.frac (617179532437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1234359064891 : Int) * (2199023255552 : Int) = (1234359064891 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.hi) = N3.frac (1234359064891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P00AtanValue.lo = N3.frac (1028011394045) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082P00AtanValue.hi = N3.frac (1028011394047) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((617179532437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-482332095339 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.lo) - (1 : Rat)) = N3.frac (-482332095339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (398303437432937562231 : Int) * (-482332095339 : Int) * (310502310529132858855621918720000 : Int) = (-192114531557755061684836937541309 : Int) * 282400206314498845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.lo) - (1 : Rat))) = N3.frac (-192114531557755061684836937541309) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (1028011394045 : Int) * (485159860201770091961909248 : Int) = (472207177425888748827578125 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P00AtanValue.lo) = N3.frac (472207177425888748827578125) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-192114531557755061684836937541309 : Int) * 485159860201770091961909248 + (472207177425888748827578125 : Int) * 310502310529132858855621918720000) * (310502310529132858855621918720000 : Int) = (110098061994813737564813062458691 : Int) * 310502310529132858855621918720000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P00AtanValue.lo)) = N3.frac (110098061994813737564813062458691) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1234359064891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-964664190661 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.hi) - (1 : Rat)) = N3.frac (-964664190661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (398303437432937562231 : Int) * (-964664190661 : Int) * (621004621058265717711243837440000 : Int) = (-384229063108738964933313936524691 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.hi) - (1 : Rat))) = N3.frac (-384229063108738964933313936524691) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (1028011394047 : Int) * (485159860201770091961909248 : Int) = (472207177426807429651859375 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P00AtanValue.hi) = N3.frac (472207177426807429651859375) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-384229063108738964933313936524691 : Int) * 485159860201770091961909248 + (472207177426807429651859375 : Int) * 621004621058265717711243837440000) * (621004621058265717711243837440000 : Int) = (220196123997574545021066063475309 : Int) * 621004621058265717711243837440000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P00AtanValue.hi)) = N3.frac (220196123997574545021066063475309) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (310502310529132858855621918720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (389865373795 : Int) * 310502310529132858855621918720000 ≤ (110098061994813737564813062458691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249068004850073326134990225801216 rfl
  have hInt80 : (110098061994813737564813062458691 : Int) * 1099511627776 < ((389865373795 : Int)+1) * 310502310529132858855621918720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61434305679059532720631692918783 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P00AtanValue.lo))) = N3.frac (389865373795) 1099511627776 := root129_rdn_cert (389865373795 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (621004621058265717711243837440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((389865373810 : Int)-1) * 621004621058265717711243837440000 < (220196123997574545021066063475309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541967067271193056676308565622783 rfl
  have hInt84 : (220196123997574545021066063475309 : Int) * 1099511627776 ≤ (389865373810 : Int) * 621004621058265717711243837440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79037553787072661034935271817216 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P00AtanValue.hi))) = N3.frac (389865373810) 1099511627776 := root129_rup_cert (389865373810 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P00.g.lo = N3.frac (389865373795) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (389865373795 : Int) * 1099511627776 = (389865373795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P00AtanValue.lo))) = q11EdgeS004G038082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P00.g.hi = N3.frac (194932686905) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (389865373810 : Int) * 549755813888 = (194932686905 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P00AtanValue.hi))) = q11EdgeS004G038082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P00.l.lo = N3.frac (617179532437) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (617179532437 : Int) * 1099511627776 = (617179532437 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.lo) = q11EdgeS004G038082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P00.l.hi = N3.frac (1234359064891) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1234359064891 : Int) * 2199023255552 = (1234359064891 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P00LogValue.hi) = q11EdgeS004G038082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P00.a.lo = N3.frac (1028011394045) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1028011394045 : Int) * 1099511627776 = (1028011394045 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082P00AtanValue.lo = q11EdgeS004G038082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P00.a.hi = N3.frac (1028011394047) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1028011394047 : Int) * 1099511627776 = (1028011394047 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082P00AtanValue.hi = q11EdgeS004G038082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P00_exact : edge (q11EdgeS004G038082X - pinnedEdge 0) q11EdgeS004G038082Y = q11EdgeS004G038082P00 := by
  rw [q11EdgeS004G038082P00U_exact]
  exact q11EdgeS004G038082P00AtU_exact

end Li2Lean.P0.Q11Data
end
