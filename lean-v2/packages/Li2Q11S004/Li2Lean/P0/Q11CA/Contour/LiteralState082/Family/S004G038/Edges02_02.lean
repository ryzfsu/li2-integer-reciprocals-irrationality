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
def q11EdgeS004G038082P02U : Rat := ((327703385854312850981 : Rat) / 282400206314498845000)
def q11EdgeS004G038082P02LogArgument : Rat := ((193812493487153330573698988721284312662361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082P02AtanArgument : Rat := ((327703385854312850981 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082P02U_exact : q11EdgeS004G038082X - pinnedEdge 2 = q11EdgeS004G038082P02U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (16 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (327703385854312850981 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 2) = N3.frac (327703385854312850981) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P02U = N3.frac (327703385854312850981) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (327703385854312850981 : Int) * 282400206314498845000 = (327703385854312850981 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 2) = q11EdgeS004G038082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P02LogArgument_exact : q11EdgeS004G038082P02U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P02LogArgument := by
  have hBridge1 : q11EdgeS004G038082P02U = N3.frac (327703385854312850981) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327703385854312850981 : Int) * (327703385854312850981 : Int) * (79749876526471513328433663506334025000000 : Int) = (107389509100380651960798988721284312662361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082P02U * q11EdgeS004G038082P02U) = N3.frac (107389509100380651960798988721284312662361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02U ^ 2) = (q11EdgeS004G038082P02U * q11EdgeS004G038082P02U) := pow_two q11EdgeS004G038082P02U
  have hBridge8 : (q11EdgeS004G038082P02U ^ 2) = N3.frac (107389509100380651960798988721284312662361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((107389509100380651960798988721284312662361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (193812493487153330573698988721284312662361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P02U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (193812493487153330573698988721284312662361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P02LogArgument = N3.frac (193812493487153330573698988721284312662361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193812493487153330573698988721284312662361 : Int) * 79749876526471513328433663506334025000000 = (193812493487153330573698988721284312662361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082P02U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P02AtanArgument_exact : q11EdgeS004G038082P02U / q11EdgeS004G038082Y = q11EdgeS004G038082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P02U = N3.frac (327703385854312850981) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327703385854312850981 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (327703385854312850981 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P02U / q11EdgeS004G038082Y) = N3.frac (327703385854312850981) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P02AtanArgument = N3.frac (327703385854312850981) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327703385854312850981 : Int) * 293977863770000000000 = (327703385854312850981 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P02U / q11EdgeS004G038082Y) = q11EdgeS004G038082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P02LogK : Int := 1
def q11EdgeS004G038082P02LogDown : Rat := ((167005815149 : Rat) / 137438953472)
def q11EdgeS004G038082P02LogUp : Rat := ((1336046521193 : Rat) / 1099511627776)
def q11EdgeS004G038082P02LogY : Rat := ((29566861677 : Rat) / 304444768621)
theorem q11EdgeS004G038082P02LogK_exact : logRed q11EdgeS004G038082P02LogArgument = q11EdgeS004G038082P02LogK := by
  have hBridge1 : q11EdgeS004G038082P02LogArgument = N3.frac (193812493487153330573698988721284312662361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-33065098224211143570351223306884286588759 : Int) * 193812493487153330573698988721284312662361 + (80356602584893614764005205708249417048961 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P02LogArgument.num = (193812493487153330573698988721284312662361 : Int) ∧ q11EdgeS004G038082P02LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (-33065098224211143570351223306884286588759) (80356602584893614764005205708249417048961) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193812493487153330573698988721284312662361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193812493487153330573698988721284312662361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193812493487153330573698988721284312662361 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (193812493487153330573698988721284312662361 : Int) * 1 * (318999506105886053313734654025336100000000 : Int) = (193812493487153330573698988721284312662361 : Int) * 79749876526471513328433663506334025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P02LogArgument / pow2z (2 : Int)) = N3.frac (193812493487153330573698988721284312662361) (318999506105886053313734654025336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (193812493487153330573698988721284312662361 : Int) * 3 ≤ (4 : Int) * 318999506105886053313734654025336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 694560543962084221533841649937491462012917 rfl
  have hBridge42 : (q11EdgeS004G038082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (318999506105886053313734654025336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318999506105886053313734654025336099999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (193812493487153330573698988721284312662361 : Int) * 3 < (2 : Int) * 318999506105886053313734654025336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56561531750312114906372341886819262012916 rfl
  have hBridge46 : (q11EdgeS004G038082P02LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193812493487153330573698988721284312662361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G038082P02LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G038082P02LogDown_exact : rdn (q11EdgeS004G038082P02LogArgument / pow2z q11EdgeS004G038082P02LogK) = q11EdgeS004G038082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogArgument = N3.frac (193812493487153330573698988721284312662361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193812493487153330573698988721284312662361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (193812493487153330573698988721284312662361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P02LogArgument / pow2z q11EdgeS004G038082P02LogK) = N3.frac (193812493487153330573698988721284312662361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159499753052943026656867327012668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1336046521192 : Int) * 159499753052943026656867327012668050000000 ≤ (193812493487153330573698988721284312662361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17744881304688890421381475899555797339136 rfl
  have hInt18 : (193812493487153330573698988721284312662361 : Int) * 1099511627776 < ((1336046521192 : Int)+1) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141754871748254136235485851113112252660863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P02LogArgument / pow2z q11EdgeS004G038082P02LogK)) = N3.frac (1336046521192) 1099511627776 := root129_rdn_cert (1336046521192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P02LogDown = N3.frac (167005815149) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1336046521192 : Int) * 137438953472 = (167005815149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P02LogArgument / pow2z q11EdgeS004G038082P02LogK)) = q11EdgeS004G038082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P02LogUp_exact : rup (q11EdgeS004G038082P02LogArgument / pow2z q11EdgeS004G038082P02LogK) = q11EdgeS004G038082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogArgument = N3.frac (193812493487153330573698988721284312662361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193812493487153330573698988721284312662361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (193812493487153330573698988721284312662361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P02LogArgument / pow2z q11EdgeS004G038082P02LogK) = N3.frac (193812493487153330573698988721284312662361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159499753052943026656867327012668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1336046521193 : Int)-1) * 159499753052943026656867327012668050000000 < (193812493487153330573698988721284312662361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17744881304688890421381475899555797339135 rfl
  have hInt18 : (193812493487153330573698988721284312662361 : Int) * 1099511627776 ≤ (1336046521193 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141754871748254136235485851113112252660864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P02LogArgument / pow2z q11EdgeS004G038082P02LogK)) = N3.frac (1336046521193) 1099511627776 := root129_rup_cert (1336046521193 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P02LogUp = N3.frac (1336046521193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1336046521193 : Int) * 1099511627776 = (1336046521193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P02LogArgument / pow2z q11EdgeS004G038082P02LogK)) = q11EdgeS004G038082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P02LogY_exact : logCoordinate q11EdgeS004G038082P02LogDown = q11EdgeS004G038082P02LogY := by
  have hBridge1 : q11EdgeS004G038082P02LogDown = N3.frac (167005815149) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((167005815149 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (29566861677 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P02LogDown - (1 : Rat)) = N3.frac (29566861677) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((167005815149 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (304444768621 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P02LogDown + (1 : Rat)) = N3.frac (304444768621) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29566861677 : Int) * 137438953472 * (304444768621 : Int) = (29566861677 : Int) * 137438953472 * (304444768621 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P02LogDown - (1 : Rat)) / (q11EdgeS004G038082P02LogDown + (1 : Rat))) = N3.frac (29566861677) (304444768621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P02LogDown = ((q11EdgeS004G038082P02LogDown - (1 : Rat)) / (q11EdgeS004G038082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P02LogDown = N3.frac (29566861677) (304444768621) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt23 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29566861677 : Int) * 304444768621 = (29566861677 : Int) * 304444768621 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P02LogDown = q11EdgeS004G038082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P02LogH0 : Rat := ((377414733351301503237750469074112478759071684250528945635968883920585798358521441134097282007643917748382722112766516 : Rat) / 376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055)
def q11EdgeS004G038082P02LogH1 : Rat := ((4082236621753562516278210958873221492951632888549424346001895958129533815100146891993740801527 : Rat) / 12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565)
def q11EdgeS004G038082P02LogH2 : Rat := ((8818227245689106774566992628435977065302850112131520467659292069092256 : Rat) / 43793916343784129666265128904167012196911950042890004020870987623574655)
def q11EdgeS004G038082P02LogH3 : Rat := ((13599639416611738761497714549448853752169247585 : Rat) / 94498898966841960176690752282008692869346101691)
def q11EdgeS004G038082P02LogH4 : Rat := ((1027420582332478149929012 : Rat) / 9175975096928728397922459)
def q11EdgeS004G038082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P02LogP1 : Rat := ((874199309426851252329 : Rat) / 92686617140694226241641)
def q11EdgeS004G038082P02LogP2 : Rat := ((764224432602383620845794872936835627924241 : Rat) / 8590808996985632743335522934728062988122372881)
def q11EdgeS004G038082P02LogP3 : Rat := ((668084471228130989213058778545629558284488304443356353586807289 : Rat) / 796253024432438721204820525530309312671126364416181891288563411337721)
def q11EdgeS004G038082P02LogP4 : Rat := ((584038983386435185336827919380621114645163955386416683552947078332510923322435426081 : Rat) / 73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161)
def q11EdgeS004G038082P02LogP5 : Rat := ((510566475954781890462197783586460901485601682790660409568281047282244278968318982372384433113909558592649 : Rat) / 6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201)
def q11EdgeS004G038082P02LogP6 : Rat := ((446336860696171383546269908952454886391799021392955896559511483221115095911569319684844245852131625110685800474056828423529521 : Rat) / 634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841)
theorem q11EdgeS004G038082P02LogH6_exact : hsum (q11EdgeS004G038082P02LogY ^ 2) 6 0 = q11EdgeS004G038082P02LogH6 := by
  have hBridge1 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt2 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge6 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge8 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P02LogH5_exact : hsum (q11EdgeS004G038082P02LogY ^ 2) 5 1 = q11EdgeS004G038082P02LogH5 := by
  have hBridge1 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt2 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge6 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge8 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874199309426851252329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 92686617140694226241641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH6)) = q11EdgeS004G038082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 5 0 q11EdgeS004G038082P02LogH6 q11EdgeS004G038082P02LogH5 q11EdgeS004G038082P02LogH6_exact hBridge32
theorem q11EdgeS004G038082P02LogH4_exact : hsum (q11EdgeS004G038082P02LogY ^ 2) 4 2 = q11EdgeS004G038082P02LogH4 := by
  have hBridge1 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt2 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge6 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge8 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogH4 = N3.frac (1027420582332478149929012) (9175975096928728397922459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1019552788547636488658051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874199309426851252329 : Int) * (1 : Int) * (1019552788547636488658051 : Int) = (874199309426851252329 : Int) * 92686617140694226241641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH5) = N3.frac (874199309426851252329) (1019552788547636488658051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1019552788547636488658051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9175975096928728397922459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1019552788547636488658051 + (874199309426851252329 : Int) * 9) * (9175975096928728397922459 : Int) = (1027420582332478149929012 : Int) * 9 * 1019552788547636488658051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH5)) = N3.frac (1027420582332478149929012) (9175975096928728397922459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9175975096928728397922459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9175975096928728397922459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1027420582332478149929012 : Int) * 9175975096928728397922459 = (1027420582332478149929012 : Int) * 9175975096928728397922459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH5)) = q11EdgeS004G038082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 4 1 q11EdgeS004G038082P02LogH5 q11EdgeS004G038082P02LogH4 q11EdgeS004G038082P02LogH5_exact hBridge32
theorem q11EdgeS004G038082P02LogH3_exact : hsum (q11EdgeS004G038082P02LogY ^ 2) 3 3 = q11EdgeS004G038082P02LogH3 := by
  have hBridge1 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt2 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge6 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge8 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogH3 = N3.frac (13599639416611738761497714549448853752169247585) (94498898966841960176690752282008692869346101691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P02LogH4 = N3.frac (1027420582332478149929012) (9175975096928728397922459) := rfl
  have hInt19 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9175975096928728397922459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94498898966841960176690752282008692869346101691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874199309426851252329 : Int) * (1027420582332478149929012 : Int) * (94498898966841960176690752282008692869346101691 : Int) = (99796707062887307684749937733326199405518772 : Int) * 92686617140694226241641 * 9175975096928728397922459 := rfl
  have hBridge23 : ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH4) = N3.frac (99796707062887307684749937733326199405518772) (94498898966841960176690752282008692869346101691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94498898966841960176690752282008692869346101691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94498898966841960176690752282008692869346101691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94498898966841960176690752282008692869346101691 + (99796707062887307684749937733326199405518772 : Int) * 7) * (94498898966841960176690752282008692869346101691 : Int) = (13599639416611738761497714549448853752169247585 : Int) * 7 * 94498898966841960176690752282008692869346101691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH4)) = N3.frac (13599639416611738761497714549448853752169247585) (94498898966841960176690752282008692869346101691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94498898966841960176690752282008692869346101691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94498898966841960176690752282008692869346101691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13599639416611738761497714549448853752169247585 : Int) * 94498898966841960176690752282008692869346101691 = (13599639416611738761497714549448853752169247585 : Int) * 94498898966841960176690752282008692869346101691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH4)) = q11EdgeS004G038082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 3 2 q11EdgeS004G038082P02LogH4 q11EdgeS004G038082P02LogH3 q11EdgeS004G038082P02LogH4_exact hBridge32
theorem q11EdgeS004G038082P02LogH2_exact : hsum (q11EdgeS004G038082P02LogY ^ 2) 2 4 = q11EdgeS004G038082P02LogH2 := by
  have hBridge1 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt2 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge6 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge8 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogH2 = N3.frac (8818227245689106774566992628435977065302850112131520467659292069092256) (43793916343784129666265128904167012196911950042890004020870987623574655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P02LogH3 = N3.frac (13599639416611738761497714549448853752169247585) (94498898966841960176690752282008692869346101691) := rfl
  have hInt19 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94498898966841960176690752282008692869346101691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8758783268756825933253025780833402439382390008578000804174197524714931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874199309426851252329 : Int) * (13599639416611738761497714549448853752169247585 : Int) * (8758783268756825933253025780833402439382390008578000804174197524714931 : Int) = (11888795386456168262793369520514925184092020710703932697018908875465 : Int) * 92686617140694226241641 * 94498898966841960176690752282008692869346101691 := rfl
  have hBridge23 : ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH3) = N3.frac (11888795386456168262793369520514925184092020710703932697018908875465) (8758783268756825933253025780833402439382390008578000804174197524714931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8758783268756825933253025780833402439382390008578000804174197524714931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43793916343784129666265128904167012196911950042890004020870987623574655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8758783268756825933253025780833402439382390008578000804174197524714931 + (11888795386456168262793369520514925184092020710703932697018908875465 : Int) * 5) * (43793916343784129666265128904167012196911950042890004020870987623574655 : Int) = (8818227245689106774566992628435977065302850112131520467659292069092256 : Int) * 5 * 8758783268756825933253025780833402439382390008578000804174197524714931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH3)) = N3.frac (8818227245689106774566992628435977065302850112131520467659292069092256) (43793916343784129666265128904167012196911950042890004020870987623574655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43793916343784129666265128904167012196911950042890004020870987623574655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43793916343784129666265128904167012196911950042890004020870987623574655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8818227245689106774566992628435977065302850112131520467659292069092256 : Int) * 43793916343784129666265128904167012196911950042890004020870987623574655 = (8818227245689106774566992628435977065302850112131520467659292069092256 : Int) * 43793916343784129666265128904167012196911950042890004020870987623574655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH3)) = q11EdgeS004G038082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 2 3 q11EdgeS004G038082P02LogH3 q11EdgeS004G038082P02LogH2 q11EdgeS004G038082P02LogH3_exact hBridge32
theorem q11EdgeS004G038082P02LogH1_exact : hsum (q11EdgeS004G038082P02LogY ^ 2) 1 5 = q11EdgeS004G038082P02LogH1 := by
  have hBridge1 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt2 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge6 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge8 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogH1 = N3.frac (4082236621753562516278210958873221492951632888549424346001895958129533815100146891993740801527) (12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P02LogH2 = N3.frac (8818227245689106774566992628435977065302850112131520467659292069092256) (43793916343784129666265128904167012196911950042890004020870987623574655) := rfl
  have hInt19 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43793916343784129666265128904167012196911950042890004020870987623574655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4059109957247911131135317596903309062177484465657386771520005675445319130053836758790233208855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874199309426851252329 : Int) * (8818227245689106774566992628435977065302850112131520467659292069092256 : Int) * (4059109957247911131135317596903309062177484465657386771520005675445319130053836758790233208855 : Int) = (7708888168550461714297787323304143591382807630679191493963427561404895015436711067835864224 : Int) * 92686617140694226241641 * 43793916343784129666265128904167012196911950042890004020870987623574655 := rfl
  have hBridge23 : ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH2) = N3.frac (7708888168550461714297787323304143591382807630679191493963427561404895015436711067835864224) (4059109957247911131135317596903309062177484465657386771520005675445319130053836758790233208855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4059109957247911131135317596903309062177484465657386771520005675445319130053836758790233208855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4059109957247911131135317596903309062177484465657386771520005675445319130053836758790233208855 + (7708888168550461714297787323304143591382807630679191493963427561404895015436711067835864224 : Int) * 3) * (12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565 : Int) = (4082236621753562516278210958873221492951632888549424346001895958129533815100146891993740801527 : Int) * 3 * 4059109957247911131135317596903309062177484465657386771520005675445319130053836758790233208855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH2)) = N3.frac (4082236621753562516278210958873221492951632888549424346001895958129533815100146891993740801527) (12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4082236621753562516278210958873221492951632888549424346001895958129533815100146891993740801527 : Int) * 12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565 = (4082236621753562516278210958873221492951632888549424346001895958129533815100146891993740801527 : Int) * 12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH2)) = q11EdgeS004G038082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 1 4 q11EdgeS004G038082P02LogH2 q11EdgeS004G038082P02LogH1 q11EdgeS004G038082P02LogH2_exact hBridge32
theorem q11EdgeS004G038082P02LogH0_exact : hsum (q11EdgeS004G038082P02LogY ^ 2) 0 6 = q11EdgeS004G038082P02LogH0 := by
  have hBridge1 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt2 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge6 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge8 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P02LogH0 = N3.frac (377414733351301503237750469074112478759071684250528945635968883920585798358521441134097282007643917748382722112766516) (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P02LogH1 = N3.frac (4082236621753562516278210958873221492951632888549424346001895958129533815100146891993740801527) (12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565) := rfl
  have hInt19 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (874199309426851252329 : Int) * (4082236621753562516278210958873221492951632888549424346001895958129533815100146891993740801527 : Int) * (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 : Int) = (1189562811884655511439175905364581481237650783533528106908473275196560829196212345385292224139798303201408061835461 : Int) * 92686617140694226241641 * 12177329871743733393405952790709927186532453396972160314560017026335957390161510276370699626565 := rfl
  have hBridge23 : ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH1) = N3.frac (1189562811884655511439175905364581481237650783533528106908473275196560829196212345385292224139798303201408061835461) (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 + (1189562811884655511439175905364581481237650783533528106908473275196560829196212345385292224139798303201408061835461 : Int) * 1) * (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 : Int) = (377414733351301503237750469074112478759071684250528945635968883920585798358521441134097282007643917748382722112766516 : Int) * 1 * 376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH1)) = N3.frac (377414733351301503237750469074112478759071684250528945635968883920585798358521441134097282007643917748382722112766516) (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (377414733351301503237750469074112478759071684250528945635968883920585798358521441134097282007643917748382722112766516 : Int) * 376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 = (377414733351301503237750469074112478759071684250528945635968883920585798358521441134097282007643917748382722112766516 : Int) * 376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P02LogY ^ 2) * q11EdgeS004G038082P02LogH1)) = q11EdgeS004G038082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 0 5 q11EdgeS004G038082P02LogH1 q11EdgeS004G038082P02LogH0 q11EdgeS004G038082P02LogH1_exact hBridge32
theorem q11EdgeS004G038082P02LogP0_exact : (q11EdgeS004G038082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P02LogP0 := by
  have hBridge1 : q11EdgeS004G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P02LogP1_exact : (q11EdgeS004G038082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P02LogP1 := by
  have hBridge1 : q11EdgeS004G038082P02LogP1 = N3.frac (874199309426851252329) (92686617140694226241641) := rfl
  have hBridge2 : q11EdgeS004G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt4 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge8 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge10 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (874199309426851252329 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 1 * 92686617140694226241641 := rfl
  have hBridge15 : (q11EdgeS004G038082P02LogP0 * (q11EdgeS004G038082P02LogY ^ 2)) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (874199309426851252329 : Int) * 92686617140694226241641 = (874199309426851252329 : Int) * 92686617140694226241641 := rfl
  have hBridge19 : (q11EdgeS004G038082P02LogP0 * (q11EdgeS004G038082P02LogY ^ 2)) = q11EdgeS004G038082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 0 q11EdgeS004G038082P02LogP0 q11EdgeS004G038082P02LogP1 q11EdgeS004G038082P02LogP0_exact hBridge19
theorem q11EdgeS004G038082P02LogP2_exact : (q11EdgeS004G038082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P02LogP2 := by
  have hBridge1 : q11EdgeS004G038082P02LogP2 = N3.frac (764224432602383620845794872936835627924241) (8590808996985632743335522934728062988122372881) := rfl
  have hBridge2 : q11EdgeS004G038082P02LogP1 = N3.frac (874199309426851252329) (92686617140694226241641) := rfl
  have hBridge3 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt4 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge8 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge10 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge9.trans hBridge8
  have hInt11 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8590808996985632743335522934728062988122372881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874199309426851252329 : Int) * (874199309426851252329 : Int) * (8590808996985632743335522934728062988122372881 : Int) = (764224432602383620845794872936835627924241 : Int) * 92686617140694226241641 * 92686617140694226241641 := rfl
  have hBridge15 : (q11EdgeS004G038082P02LogP1 * (q11EdgeS004G038082P02LogY ^ 2)) = N3.frac (764224432602383620845794872936835627924241) (8590808996985632743335522934728062988122372881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8590808996985632743335522934728062988122372881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8590808996985632743335522934728062988122372881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (764224432602383620845794872936835627924241 : Int) * 8590808996985632743335522934728062988122372881 = (764224432602383620845794872936835627924241 : Int) * 8590808996985632743335522934728062988122372881 := rfl
  have hBridge19 : (q11EdgeS004G038082P02LogP1 * (q11EdgeS004G038082P02LogY ^ 2)) = q11EdgeS004G038082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 1 q11EdgeS004G038082P02LogP1 q11EdgeS004G038082P02LogP2 q11EdgeS004G038082P02LogP1_exact hBridge19
theorem q11EdgeS004G038082P02LogP3_exact : (q11EdgeS004G038082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P02LogP3 := by
  have hBridge1 : q11EdgeS004G038082P02LogP3 = N3.frac (668084471228130989213058778545629558284488304443356353586807289) (796253024432438721204820525530309312671126364416181891288563411337721) := rfl
  have hBridge2 : q11EdgeS004G038082P02LogP2 = N3.frac (764224432602383620845794872936835627924241) (8590808996985632743335522934728062988122372881) := rfl
  have hBridge3 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt4 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge8 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge10 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge9.trans hBridge8
  have hInt11 : (8590808996985632743335522934728062988122372881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (796253024432438721204820525530309312671126364416181891288563411337721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (764224432602383620845794872936835627924241 : Int) * (874199309426851252329 : Int) * (796253024432438721204820525530309312671126364416181891288563411337721 : Int) = (668084471228130989213058778545629558284488304443356353586807289 : Int) * 8590808996985632743335522934728062988122372881 * 92686617140694226241641 := rfl
  have hBridge15 : (q11EdgeS004G038082P02LogP2 * (q11EdgeS004G038082P02LogY ^ 2)) = N3.frac (668084471228130989213058778545629558284488304443356353586807289) (796253024432438721204820525530309312671126364416181891288563411337721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (796253024432438721204820525530309312671126364416181891288563411337721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (796253024432438721204820525530309312671126364416181891288563411337721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (668084471228130989213058778545629558284488304443356353586807289 : Int) * 796253024432438721204820525530309312671126364416181891288563411337721 = (668084471228130989213058778545629558284488304443356353586807289 : Int) * 796253024432438721204820525530309312671126364416181891288563411337721 := rfl
  have hBridge19 : (q11EdgeS004G038082P02LogP2 * (q11EdgeS004G038082P02LogY ^ 2)) = q11EdgeS004G038082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 2 q11EdgeS004G038082P02LogP2 q11EdgeS004G038082P02LogP3 q11EdgeS004G038082P02LogP2_exact hBridge19
theorem q11EdgeS004G038082P02LogP4_exact : (q11EdgeS004G038082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P02LogP4 := by
  have hBridge1 : q11EdgeS004G038082P02LogP4 = N3.frac (584038983386435185336827919380621114645163955386416683552947078332510923322435426081) (73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161) := rfl
  have hBridge2 : q11EdgeS004G038082P02LogP3 = N3.frac (668084471228130989213058778545629558284488304443356353586807289) (796253024432438721204820525530309312671126364416181891288563411337721) := rfl
  have hBridge3 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt4 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge8 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge10 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge9.trans hBridge8
  have hInt11 : (796253024432438721204820525530309312671126364416181891288563411337721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (668084471228130989213058778545629558284488304443356353586807289 : Int) * (874199309426851252329 : Int) * (73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161 : Int) = (584038983386435185336827919380621114645163955386416683552947078332510923322435426081 : Int) * 796253024432438721204820525530309312671126364416181891288563411337721 * 92686617140694226241641 := rfl
  have hBridge15 : (q11EdgeS004G038082P02LogP3 * (q11EdgeS004G038082P02LogY ^ 2)) = N3.frac (584038983386435185336827919380621114645163955386416683552947078332510923322435426081) (73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (584038983386435185336827919380621114645163955386416683552947078332510923322435426081 : Int) * 73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161 = (584038983386435185336827919380621114645163955386416683552947078332510923322435426081 : Int) * 73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161 := rfl
  have hBridge19 : (q11EdgeS004G038082P02LogP3 * (q11EdgeS004G038082P02LogY ^ 2)) = q11EdgeS004G038082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 3 q11EdgeS004G038082P02LogP3 q11EdgeS004G038082P02LogP4 q11EdgeS004G038082P02LogP3_exact hBridge19
theorem q11EdgeS004G038082P02LogP5_exact : (q11EdgeS004G038082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P02LogP5 := by
  have hBridge1 : q11EdgeS004G038082P02LogP5 = N3.frac (510566475954781890462197783586460901485601682790660409568281047282244278968318982372384433113909558592649) (6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201) := rfl
  have hBridge2 : q11EdgeS004G038082P02LogP4 = N3.frac (584038983386435185336827919380621114645163955386416683552947078332510923322435426081) (73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161) := rfl
  have hBridge3 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt4 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge8 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge10 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge9.trans hBridge8
  have hInt11 : (73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (584038983386435185336827919380621114645163955386416683552947078332510923322435426081 : Int) * (874199309426851252329 : Int) * (6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201 : Int) = (510566475954781890462197783586460901485601682790660409568281047282244278968318982372384433113909558592649 : Int) * 73801999222689293293369410852787437494136081193770668573091012280823984182797031978004240161 * 92686617140694226241641 := rfl
  have hBridge15 : (q11EdgeS004G038082P02LogP4 * (q11EdgeS004G038082P02LogY ^ 2)) = N3.frac (510566475954781890462197783586460901485601682790660409568281047282244278968318982372384433113909558592649) (6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (510566475954781890462197783586460901485601682790660409568281047282244278968318982372384433113909558592649 : Int) * 6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201 = (510566475954781890462197783586460901485601682790660409568281047282244278968318982372384433113909558592649 : Int) * 6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201 := rfl
  have hBridge19 : (q11EdgeS004G038082P02LogP4 * (q11EdgeS004G038082P02LogY ^ 2)) = q11EdgeS004G038082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 4 q11EdgeS004G038082P02LogP4 q11EdgeS004G038082P02LogP5 q11EdgeS004G038082P02LogP4_exact hBridge19
theorem q11EdgeS004G038082P02LogP6_exact : (q11EdgeS004G038082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P02LogP6 := by
  have hBridge1 : q11EdgeS004G038082P02LogP6 = N3.frac (446336860696171383546269908952454886391799021392955896559511483221115095911569319684844245852131625110685800474056828423529521) (634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841) := rfl
  have hBridge2 : q11EdgeS004G038082P02LogP5 = N3.frac (510566475954781890462197783586460901485601682790660409568281047282244278968318982372384433113909558592649) (6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201) := rfl
  have hBridge3 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hInt4 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge8 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge10 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge9.trans hBridge8
  have hInt11 : (6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (510566475954781890462197783586460901485601682790660409568281047282244278968318982372384433113909558592649 : Int) * (874199309426851252329 : Int) * (634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841 : Int) = (446336860696171383546269908952454886391799021392955896559511483221115095911569319684844245852131625110685800474056828423529521 : Int) * 6840457646171215413205659875795416314142436972127189409619280193552531591442276887067490723336438535366932982744201 * 92686617140694226241641 := rfl
  have hBridge15 : (q11EdgeS004G038082P02LogP5 * (q11EdgeS004G038082P02LogY ^ 2)) = N3.frac (446336860696171383546269908952454886391799021392955896559511483221115095911569319684844245852131625110685800474056828423529521) (634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446336860696171383546269908952454886391799021392955896559511483221115095911569319684844245852131625110685800474056828423529521 : Int) * 634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841 = (446336860696171383546269908952454886391799021392955896559511483221115095911569319684844245852131625110685800474056828423529521 : Int) * 634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841 := rfl
  have hBridge19 : (q11EdgeS004G038082P02LogP5 * (q11EdgeS004G038082P02LogY ^ 2)) = q11EdgeS004G038082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02LogY ^ 2) 5 q11EdgeS004G038082P02LogP5 q11EdgeS004G038082P02LogP6 q11EdgeS004G038082P02LogP5_exact hBridge19
def q11EdgeS004G038082P02LogPositive : QI := ⟨((244090473567 : Rat) / 274877906944), ((488180947135 : Rat) / 549755813888)⟩
theorem q11EdgeS004G038082P02LogPositive_exact : logPos q11EdgeS004G038082P02LogArgument q11EdgeS004G038082P02LogK = q11EdgeS004G038082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P02LogArgument q11EdgeS004G038082P02LogK q11EdgeS004G038082P02LogDown q11EdgeS004G038082P02LogUp q11EdgeS004G038082P02LogY q11EdgeS004G038082P02LogH0 q11EdgeS004G038082P02LogP6 q11EdgeS004G038082P02LogPositive
    q11EdgeS004G038082P02LogDown_exact q11EdgeS004G038082P02LogUp_exact q11EdgeS004G038082P02LogY_exact q11EdgeS004G038082P02LogH0_exact q11EdgeS004G038082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P02LogDown = N3.frac (167005815149) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G038082P02LogUp = N3.frac (1336046521193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P02LogY = N3.frac (29566861677) (304444768621) := rfl
  have hBridge7 : q11EdgeS004G038082P02LogH0 = N3.frac (377414733351301503237750469074112478759071684250528945635968883920585798358521441134097282007643917748382722112766516) (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055) := rfl
  have hBridge8 : q11EdgeS004G038082P02LogP6 = N3.frac (446336860696171383546269908952454886391799021392955896559511483221115095911569319684844245852131625110685800474056828423529521) (634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (167005815149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167005815148 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (304444768621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304444768620 rfl
  have hInt15 : (0 : Int) * 304444768621 ≤ (29566861677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29566861677 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G038082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29566861677 : Int) * (377414733351301503237750469074112478759071684250528945635968883920585798358521441134097282007643917748382722112766516 : Int) * (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 : Int) = (11158969215859770194152735763756149921009073097162808749703344786756029752877017104250552345381668572736797235164896774369207332 : Int) * 304444768621 * 376225170539416847726311293168747897277834033466995417529060410645389237529325228788711989783504119445181314050931055 := rfl
  have hBridge21 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0) = N3.frac (11158969215859770194152735763756149921009073097162808749703344786756029752877017104250552345381668572736797235164896774369207332) (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11158969215859770194152735763756149921009073097162808749703344786756029752877017104250552345381668572736797235164896774369207332 : Int) * (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 : Int) = (22317938431719540388305471527512299842018146194325617499406689573512059505754034208501104690763337145473594470329793548738414664 : Int) * 1 * 114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) = N3.frac (22317938431719540388305471527512299842018146194325617499406689573512059505754034208501104690763337145473594470329793548738414664) (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (193023730893477218431416355734114981665576250433409122226367018505009290282683676355447968388542462951329096123270757080056438098496235125000865143261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29566861677 : Int) * (446336860696171383546269908952454886391799021392955896559511483221115095911569319684844245852131625110685800474056828423529521 : Int) * (193023730893477218431416355734114981665576250433409122226367018505009290282683676355447968388542462951329096123270757080056438098496235125000865143261 : Int) = (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717 : Int) * 304444768621 * 634018878917805855095065781258816480971192829795315697208749439039057122635226903288323422416290687021471755044043973183684768566717473841 := rfl
  have hBridge31 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) = N3.frac (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717) (193023730893477218431416355734114981665576250433409122226367018505009290282683676355447968388542462951329096123270757080056438098496235125000865143261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (304444768621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29566861677 : Int) * (29566861677 : Int) * (92686617140694226241641 : Int) = (874199309426851252329 : Int) * 304444768621 * 304444768621 := rfl
  have hBridge36 : (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) = N3.frac (874199309426851252329) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G038082P02LogY ^ 2) = (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogY) := pow_two q11EdgeS004G038082P02LogY
  have hBridge38 : (q11EdgeS004G038082P02LogY ^ 2) = N3.frac (874199309426851252329) (92686617140694226241641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 92686617140694226241641 - (874199309426851252329 : Int) * 1) * (92686617140694226241641 : Int) = (91812417831267374989312 : Int) * 1 * 92686617140694226241641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2)) = N3.frac (91812417831267374989312) (92686617140694226241641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (193023730893477218431416355734114981665576250433409122226367018505009290282683676355447968388542462951329096123270757080056438098496235125000865143261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (92686617140694226241641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191203174512679218360970091283799022127537553901873630358678632450632885007618171806401496435354977834064559754141042141921943796136179093826439217152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (91812417831267374989312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717 : Int) * 92686617140694226241641 * (191203174512679218360970091283799022127537553901873630358678632450632885007618171806401496435354977834064559754141042141921943796136179093826439217152 : Int) = (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717 : Int) * 193023730893477218431416355734114981665576250433409122226367018505009290282683676355447968388542462951329096123270757080056438098496235125000865143261 * (91812417831267374989312 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))) = N3.frac (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717) (191203174512679218360970091283799022127537553901873630358678632450632885007618171806401496435354977834064559754141042141921943796136179093826439217152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (191203174512679218360970091283799022127537553901873630358678632450632885007618171806401496435354977834064559754141042141921943796136179093826439217152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717 : Int) * (95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576 : Int) = (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717 : Int) * 1 * 191203174512679218360970091283799022127537553901873630358678632450632885007618171806401496435354977834064559754141042141921943796136179093826439217152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2)))) = N3.frac (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717) (95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G038082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G038082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G038082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1336046521193 : Int) * 137438953472 - (167005815149 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G038082P02LogUp - q11EdgeS004G038082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1336046521192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (167005815149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1336046521192 : Int) = (1 : Int) * 1099511627776 * (167005815149 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G038082P02LogUp - q11EdgeS004G038082P02LogDown) / q11EdgeS004G038082P02LogDown) = N3.frac (1) (1336046521192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22317938431719540388305471527512299842018146194325617499406689573512059505754034208501104690763337145473594470329793548738414664 : Int) * 95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576 - (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717 : Int) * 114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155) * (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) = (1024531944212041459331829155603125001246290771113083029203816099589810517833071863202154176789766677723416798489342828609463775191440316915361093366149 : Int) * 114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 * 95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) = N3.frac (1024531944212041459331829155603125001246290771113083029203816099589810517833071863202154176789766677723416798489342828609463775191440316915361093366149) (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G038082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1024531944212041459331829155603125001246290771113083029203816099589810517833071863202154176789766677723416798489342828609463775191440316915361093366149 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680) * (501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 : Int) = (445285828659090836180093683175760924835125084599766361496544635348062735104958588631767969058732377837073319878410357306769781256790113510012108496842759787163428981 : Int) * 5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) + ((q11EdgeS004G038082P02LogK : Rat) * L2.lo)) = N3.frac (445285828659090836180093683175760924835125084599766361496544635348062735104958588631767969058732377837073319878410357306769781256790113510012108496842759787163428981) (501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22317938431719540388305471527512299842018146194325617499406689573512059505754034208501104690763337145473594470329793548738414664 : Int) * 95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576 + (13196780221550117220798276127304617595529071292709490855736596223091816446513958299118783050399356755244866877224459273035819319533066717 : Int) * 114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155) * (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) = (1024531944213493105156199668497412811620294279048591227046014143583941543417611963011270712202669743858960727732419763965958465711474257040509730705019 : Int) * 114539784994269027966306031582578751495030458070898590329702084262466771700099028980837309826247427527088572049628441249098425155 * 95601587256339609180485045641899511063768776950936815179339316225316442503809085903200748217677488917032279877070521070960971898068089546913219608576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) = N3.frac (1024531944213493105156199668497412811620294279048591227046014143583941543417611963011270712202669743858960727732419763965958465711474257040509730705019) (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1336046521192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1024531944213493105156199668497412811620294279048591227046014143583941543417611963011270712202669743858960727732419763965958465711474257040509730705019 : Int) * 1336046521192 + (1 : Int) * 5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680) * (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) = (1024531944217428662201329724677740761984892029936716562437521413142330121892254611529179701398142163510163544881483568534346416464404938044716360552059 : Int) * 5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 * 1336046521192 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) + ((q11EdgeS004G038082P02LogUp - q11EdgeS004G038082P02LogDown) / q11EdgeS004G038082P02LogDown)) = N3.frac (1024531944217428662201329724677740761984892029936716562437521413142330121892254611529179701398142163510163544881483568534346416464404938044716360552059) (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G038082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1024531944217428662201329724677740761984892029936716562437521413142330121892254611529179701398142163510163544881483568534346416464404938044716360552059 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680) * (501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 : Int) = (445285828659604599881986407820776111072796739905050671488592192824566214957067201714598200624788151144055626124606436734042522256603527109813946479049461535542204299 : Int) * 5258087299098678504926677510304473108507282732301524834863662392392404337709499724676041151972261890436775393238878658902853454393744925080227078471680 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) + ((q11EdgeS004G038082P02LogUp - q11EdgeS004G038082P02LogDown) / q11EdgeS004G038082P02LogDown)) + ((q11EdgeS004G038082P02LogK : Rat) * L2.hi)) = N3.frac (445285828659604599881986407820776111072796739905050671488592192824566214957067201714598200624788151144055626124606436734042522256603527109813946479049461535542204299) (501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (976361894268 : Int) * 501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 ≤ (445285828659090836180093683175760924835125084599766361496544635348062735104958588631767969058732377837073319878410357306769781256790113510012108496842759787163428981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282197271556978676086501571342726575577234082301319574063241290525740214782706265601843445229033577891458903058504557412910181030477348155051146304217108637082976256 rfl
  have hInt114 : (445285828659090836180093683175760924835125084599766361496544635348062735104958588631767969058732377837073319878410357306769781256790113510012108496842759787163428981 : Int) * 1099511627776 < ((976361894268 : Int)+1) * 501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219253009500253084408367423399139832628492801806415567201069774422571050944289176280866167805430484840930107679761305901036872344170262040130421695782891362917023743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) + ((q11EdgeS004G038082P02LogK : Rat) * L2.lo))) = N3.frac (976361894268) 1099511627776 := root129_rdn_cert (976361894268 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((976361894270 : Int)-1) * 501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 < (445285828659604599881986407820776111072796739905050671488592192824566214957067201714598200624788151144055626124606436734042522256603527109813946479049461535542204299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345636154660040202164031761023015104301045092022775968994190230697789865708148249976134808957135602344653391470275959117063227053084448812583542160309527540635009023 rfl
  have hInt118 : (445285828659604599881986407820776111072796739905050671488592192824566214957067201714598200624788151144055626124606436734042522256603527109813946479049461535542204299 : Int) * 1099511627776 ≤ (976361894270 : Int) * 501450281057231760494868994741866408205726884107735141264311064948311265726995441882709613034464062732389010738265863313947053374647610195181568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155814126397191558330837233718851303904681792084959172270120834250521400018847191906574804077328460387735619267989904196883826321563161382598025839690472459364990976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) + ((q11EdgeS004G038082P02LogUp - q11EdgeS004G038082P02LogDown) / q11EdgeS004G038082P02LogDown)) + ((q11EdgeS004G038082P02LogK : Rat) * L2.hi))) = N3.frac (976361894270) 1099511627776 := root129_rup_cert (976361894270 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G038082P02LogPositive.lo = N3.frac (244090473567) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G038082P02LogPositive.hi = N3.frac (488180947135) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (976361894268 : Int) * 274877906944 = (244090473567 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) + ((q11EdgeS004G038082P02LogK : Rat) * L2.lo))) = q11EdgeS004G038082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (976361894270 : Int) * 549755813888 = (488180947135 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P02LogY * q11EdgeS004G038082P02LogP6) / ((1 : Rat) - (q11EdgeS004G038082P02LogY ^ 2))))) + ((q11EdgeS004G038082P02LogUp - q11EdgeS004G038082P02LogDown) / q11EdgeS004G038082P02LogDown)) + ((q11EdgeS004G038082P02LogK : Rat) * L2.hi))) = q11EdgeS004G038082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G038082P02LogValue : QI := ⟨((244090473567 : Rat) / 274877906944), ((488180947135 : Rat) / 549755813888)⟩
theorem q11EdgeS004G038082P02LogValue_exact : logI q11EdgeS004G038082P02LogArgument = q11EdgeS004G038082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P02LogArgument q11EdgeS004G038082P02LogK q11EdgeS004G038082P02LogPositive q11EdgeS004G038082P02LogValue q11EdgeS004G038082P02LogK_exact q11EdgeS004G038082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P02LogArgument = N3.frac (193812493487153330573698988721284312662361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (193812493487153330573698988721284312662361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193812493487153330573698988721284312662360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P02LogPositive.lo = N3.frac (244090473567) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G038082P02LogPositive.hi = N3.frac (488180947135) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G038082P02LogValue.lo = N3.frac (244090473567) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G038082P02LogValue.hi = N3.frac (488180947135) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (244090473567 : Int) * 274877906944 = (244090473567 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G038082P02LogPositive.lo = q11EdgeS004G038082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (488180947135 : Int) * 549755813888 = (488180947135 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G038082P02LogPositive.hi = q11EdgeS004G038082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P02AtanMagnitude : Rat := ((327703385854312850981 : Rat) / 293977863770000000000)
def q11EdgeS004G038082P02AtanReduced : Rat := ((293977863770000000000 : Rat) / 327703385854312850981)
def q11EdgeS004G038082P02AtanRatio : Rat := ((192801297517061447057 : Rat) / 2192747134727251403924)
def q11EdgeS004G038082P02AtanDown : Rat := ((24169142113 : Rat) / 274877906944)
def q11EdgeS004G038082P02AtanUp : Rat := ((96676568453 : Rat) / 1099511627776)
def q11EdgeS004G038082P02AtanIndex : Nat := 3
theorem q11EdgeS004G038082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P02AtanArgument = q11EdgeS004G038082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P02AtanArgument = N3.frac (327703385854312850981) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (327703385854312850981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327703385854312850981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P02AtanMagnitude = N3.frac (327703385854312850981) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (327703385854312850981 : Int) * 293977863770000000000 = (327703385854312850981 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P02AtanArgument = q11EdgeS004G038082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P02AtanMagnitude = q11EdgeS004G038082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P02AtanMagnitude = N3.frac (327703385854312850981) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (1 : Int) * 293977863770000000000 < (327703385854312850981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33725522084312850980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293977863770000000000 * (327703385854312850981 : Int) = (293977863770000000000 : Int) * 1 * (327703385854312850981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082P02AtanMagnitude) = N3.frac (293977863770000000000) (327703385854312850981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082P02AtanReduced = N3.frac (293977863770000000000) (327703385854312850981) := rfl
  have hInt14 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293977863770000000000 : Int) * 327703385854312850981 = (293977863770000000000 : Int) * 327703385854312850981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082P02AtanMagnitude) = q11EdgeS004G038082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082P02AtanIndex_exact : atIdx q11EdgeS004G038082P02AtanReduced = q11EdgeS004G038082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P02AtanReduced = N3.frac (293977863770000000000) (327703385854312850981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (327703385854312850981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327703385854312850980 rfl
  have hInt12 : (1 : Int) * 327703385854312850981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2024119524305687149019 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (327703385854312850981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327703385854312850980 rfl
  have hInt24 : (3 : Int) * 327703385854312850981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1368712752597061447057 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (327703385854312850981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327703385854312850980 rfl
  have hInt36 : (5 : Int) * 327703385854312850981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713305980888435745095 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G038082P02AtanIndex]
theorem q11EdgeS004G038082P02AtanRatio_exact : (q11EdgeS004G038082P02AtanReduced - (q11EdgeS004G038082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P02AtanReduced * ((q11EdgeS004G038082P02AtanIndex : Rat) / 4)) = q11EdgeS004G038082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P02AtanReduced = N3.frac (293977863770000000000) (327703385854312850981) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G038082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1310813543417251403924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293977863770000000000 : Int) * 4 - (3 : Int) * 327703385854312850981) * (1310813543417251403924 : Int) = (192801297517061447057 : Int) * 327703385854312850981 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082P02AtanReduced - ((q11EdgeS004G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (192801297517061447057) (1310813543417251403924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293977863770000000000 : Int) * (3 : Int) * (327703385854312850981 : Int) = (220483397827500000000 : Int) * 327703385854312850981 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082P02AtanReduced * ((q11EdgeS004G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (220483397827500000000) (327703385854312850981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 327703385854312850981 + (220483397827500000000 : Int) * 1) * (327703385854312850981 : Int) = (548186783681812850981 : Int) * 1 * 327703385854312850981 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P02AtanReduced * ((q11EdgeS004G038082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (548186783681812850981) (327703385854312850981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1310813543417251403924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (327703385854312850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2192747134727251403924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548186783681812850981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192801297517061447057 : Int) * 327703385854312850981 * (2192747134727251403924 : Int) = (192801297517061447057 : Int) * 1310813543417251403924 * (548186783681812850981 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P02AtanReduced - ((q11EdgeS004G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P02AtanReduced * ((q11EdgeS004G038082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192801297517061447057) (2192747134727251403924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P02AtanRatio = N3.frac (192801297517061447057) (2192747134727251403924) := rfl
  have hInt35 : (2192747134727251403924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2192747134727251403924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192801297517061447057 : Int) * 2192747134727251403924 = (192801297517061447057 : Int) * 2192747134727251403924 := rfl
  have hBridge38 : ((q11EdgeS004G038082P02AtanReduced - ((q11EdgeS004G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P02AtanReduced * ((q11EdgeS004G038082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P02AtanDown_exact : rdn q11EdgeS004G038082P02AtanRatio = q11EdgeS004G038082P02AtanDown := by
  have hBridge1 : q11EdgeS004G038082P02AtanRatio = N3.frac (192801297517061447057) (2192747134727251403924) := rfl
  have hInt2 : 0 < (2192747134727251403924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96676568452 : Int) * 2192747134727251403924 ≤ (192801297517061447057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1923112084584427249584 rfl
  have hInt4 : (192801297517061447057 : Int) * 1099511627776 < ((96676568452 : Int)+1) * 2192747134727251403924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269635050142824154339 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P02AtanRatio) = N3.frac (96676568452) 1099511627776 := root129_rdn_cert (96676568452 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96676568452 : Int) * 274877906944 = (24169142113 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P02AtanRatio) = q11EdgeS004G038082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P02AtanUp_exact : rup q11EdgeS004G038082P02AtanRatio = q11EdgeS004G038082P02AtanUp := by
  have hBridge1 : q11EdgeS004G038082P02AtanRatio = N3.frac (192801297517061447057) (2192747134727251403924) := rfl
  have hInt2 : 0 < (2192747134727251403924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96676568453 : Int)-1) * 2192747134727251403924 < (192801297517061447057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923112084584427249583 rfl
  have hInt4 : (192801297517061447057 : Int) * 1099511627776 ≤ (96676568453 : Int) * 2192747134727251403924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269635050142824154340 rfl
  have hBridge5 : (rup q11EdgeS004G038082P02AtanRatio) = N3.frac (96676568453) 1099511627776 := root129_rup_cert (96676568453 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P02AtanUp = N3.frac (96676568453) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96676568453 : Int) * 1099511627776 = (96676568453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P02AtanRatio) = q11EdgeS004G038082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P02AtanH0 : Rat := ((8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G038082P02AtanH1 : Rat := ((37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G038082P02AtanH2 : Rat := ((297290980426946048390713869646420497659915188823394315457200351572277253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G038082P02AtanH3 : Rat := ((561813039929463237522678870849821547336611506879 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G038082P02AtanH4 : Rat := ((825879174110752046667575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G038082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P02AtanP1 : Rat := ((584147430478390104769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G038082P02AtanP2 : Rat := ((341228220534505600705341279680894796543361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G038082P02AtanP3 : Rat := ((199327588231944877144272867299551410585621004318275407841388609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G038082P02AtanP4 : Rat := ((116436698489145189703124935901445527162221738043296449423495777357262970793953176321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G038082P02AtanP5 : Rat := ((68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G038082P02AtanP6 : Rat := ((39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G038082P02AtanH6_exact : hsum (-q11EdgeS004G038082P02AtanDown ^ 2) 6 0 = q11EdgeS004G038082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge8 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (-584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P02AtanH5_exact : hsum (-q11EdgeS004G038082P02AtanDown ^ 2) 5 1 = q11EdgeS004G038082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge8 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (-584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-584147430478390104769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH6)) = q11EdgeS004G038082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P02AtanDown ^ 2) 5 0 q11EdgeS004G038082P02AtanH6 q11EdgeS004G038082P02AtanH5 q11EdgeS004G038082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1f48848f3dd9db4 : q11EdgeS004G038082P02AtanH4 = N3.frac (825879174110752046667575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanH4_exact : hsum (-q11EdgeS004G038082P02AtanDown ^ 2) 4 2 = q11EdgeS004G038082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge8 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (-584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P02AtanH4 = N3.frac (825879174110752046667575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b1f48848f3dd9db4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-584147430478390104769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-584147430478390104769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH5) = N3.frac (-584147430478390104769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-584147430478390104769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825879174110752046667575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH5)) = N3.frac (825879174110752046667575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825879174110752046667575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825879174110752046667575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH5)) = q11EdgeS004G038082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P02AtanDown ^ 2) 4 1 q11EdgeS004G038082P02AtanH5 q11EdgeS004G038082P02AtanH4 q11EdgeS004G038082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd1ccd9a2ac40ae6 : q11EdgeS004G038082P02AtanH3 = N3.frac (561813039929463237522678870849821547336611506879) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanH3_exact : hsum (-q11EdgeS004G038082P02AtanDown ^ 2) 3 3 = q11EdgeS004G038082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge8 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (-584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P02AtanH3 = N3.frac (561813039929463237522678870849821547336611506879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd1ccd9a2ac40ae6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P02AtanH4 = N3.frac (825879174110752046667575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b1f48848f3dd9db4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-584147430478390104769 : Int) * (825879174110752046667575 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-482435197442410768057481864596932381565165175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH4) = N3.frac (-482435197442410768057481864596932381565165175) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-482435197442410768057481864596932381565165175 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561813039929463237522678870849821547336611506879 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH4)) = N3.frac (561813039929463237522678870849821547336611506879) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561813039929463237522678870849821547336611506879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561813039929463237522678870849821547336611506879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH4)) = q11EdgeS004G038082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P02AtanDown ^ 2) 3 2 q11EdgeS004G038082P02AtanH4 q11EdgeS004G038082P02AtanH3 q11EdgeS004G038082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75f2a0a8a46873e1 : q11EdgeS004G038082P02AtanH2 = N3.frac (297290980426946048390713869646420497659915188823394315457200351572277253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanH2_exact : hsum (-q11EdgeS004G038082P02AtanDown ^ 2) 2 4 = q11EdgeS004G038082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge8 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (-584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P02AtanH2 = N3.frac (297290980426946048390713869646420497659915188823394315457200351572277253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_75f2a0a8a46873e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P02AtanH3 = N3.frac (561813039929463237522678870849821547336611506879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd1ccd9a2ac40ae6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-584147430478390104769 : Int) * (561813039929463237522678870849821547336611506879 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-328181643684049130510798727690633449874693706747110442655295774205951 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH3) = N3.frac (-328181643684049130510798727690633449874693706747110442655295774205951) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-328181643684049130510798727690633449874693706747110442655295774205951 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297290980426946048390713869646420497659915188823394315457200351572277253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH3)) = N3.frac (297290980426946048390713869646420497659915188823394315457200351572277253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297290980426946048390713869646420497659915188823394315457200351572277253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297290980426946048390713869646420497659915188823394315457200351572277253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH3)) = q11EdgeS004G038082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P02AtanDown ^ 2) 2 3 q11EdgeS004G038082P02AtanH3 q11EdgeS004G038082P02AtanH2 q11EdgeS004G038082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f674ae9b9d62cdc2 : q11EdgeS004G038082P02AtanH1 = N3.frac (37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanH1_exact : hsum (-q11EdgeS004G038082P02AtanDown ^ 2) 1 5 = q11EdgeS004G038082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge8 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (-584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P02AtanH1 = N3.frac (37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f674ae9b9d62cdc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P02AtanH2 = N3.frac (297290980426946048390713869646420497659915188823394315457200351572277253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_75f2a0a8a46873e1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-584147430478390104769 : Int) * (297290980426946048390713869646420497659915188823394315457200351572277253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-173661762320801900189416591259655694354212982430506459763810884775811328911495138938585519557 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH2) = N3.frac (-173661762320801900189416591259655694354212982430506459763810884775811328911495138938585519557) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-173661762320801900189416591259655694354212982430506459763810884775811328911495138938585519557 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH2)) = N3.frac (37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH2)) = q11EdgeS004G038082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P02AtanDown ^ 2) 1 4 q11EdgeS004G038082P02AtanH2 q11EdgeS004G038082P02AtanH1 q11EdgeS004G038082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9b3b1c9cb712021f : q11EdgeS004G038082P02AtanH0 = N3.frac (8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanH0_exact : hsum (-q11EdgeS004G038082P02AtanDown ^ 2) 0 6 = q11EdgeS004G038082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge8 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (-584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P02AtanH0 = N3.frac (8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9b3b1c9cb712021f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P02AtanH1 = N3.frac (37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f674ae9b9d62cdc2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-584147430478390104769 : Int) * (37470763080340500974051459730545652721876922932515995451992064619293155090714967191330597988923 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-21888449971445429444683126314517159906050028622493473357182518708800836265812835509921785949369581358326294671473787 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH1) = N3.frac (-21888449971445429444683126314517159906050028622493473357182518708800836265812835509921785949369581358326294671473787) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-21888449971445429444683126314517159906050028622493473357182518708800836265812835509921785949369581358326294671473787 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH1)) = N3.frac (8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P02AtanDown ^ 2)) * q11EdgeS004G038082P02AtanH1)) = q11EdgeS004G038082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P02AtanDown ^ 2) 0 5 q11EdgeS004G038082P02AtanH1 q11EdgeS004G038082P02AtanH0 q11EdgeS004G038082P02AtanH1_exact hBridge33
theorem q11EdgeS004G038082P02AtanP0_exact : (q11EdgeS004G038082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b20f5ff2ce6d4067 : q11EdgeS004G038082P02AtanP1 = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanP1_exact : (q11EdgeS004G038082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P02AtanP1 = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b20f5ff2ce6d4067
  have hBridge2 : q11EdgeS004G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge10 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (584147430478390104769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P02AtanP0 * (q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584147430478390104769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (584147430478390104769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P02AtanP0 * (q11EdgeS004G038082P02AtanDown ^ 2)) = q11EdgeS004G038082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02AtanDown ^ 2) 0 q11EdgeS004G038082P02AtanP0 q11EdgeS004G038082P02AtanP1 q11EdgeS004G038082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a884b008b2a7cde : q11EdgeS004G038082P02AtanP2 = N3.frac (341228220534505600705341279680894796543361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanP2_exact : (q11EdgeS004G038082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P02AtanP2 = N3.frac (341228220534505600705341279680894796543361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5a884b008b2a7cde
  have hBridge2 : q11EdgeS004G038082P02AtanP1 = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b20f5ff2ce6d4067
  have hBridge3 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge10 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584147430478390104769 : Int) * (584147430478390104769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (341228220534505600705341279680894796543361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P02AtanP1 * (q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (341228220534505600705341279680894796543361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341228220534505600705341279680894796543361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (341228220534505600705341279680894796543361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P02AtanP1 * (q11EdgeS004G038082P02AtanDown ^ 2)) = q11EdgeS004G038082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02AtanDown ^ 2) 1 q11EdgeS004G038082P02AtanP1 q11EdgeS004G038082P02AtanP2 q11EdgeS004G038082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f4ee1f8f675f9d7 : q11EdgeS004G038082P02AtanP3 = N3.frac (199327588231944877144272867299551410585621004318275407841388609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanP3_exact : (q11EdgeS004G038082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P02AtanP3 = N3.frac (199327588231944877144272867299551410585621004318275407841388609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5f4ee1f8f675f9d7
  have hBridge2 : q11EdgeS004G038082P02AtanP2 = N3.frac (341228220534505600705341279680894796543361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5a884b008b2a7cde
  have hBridge3 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge10 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (341228220534505600705341279680894796543361 : Int) * (584147430478390104769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (199327588231944877144272867299551410585621004318275407841388609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P02AtanP2 * (q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (199327588231944877144272867299551410585621004318275407841388609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199327588231944877144272867299551410585621004318275407841388609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (199327588231944877144272867299551410585621004318275407841388609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P02AtanP2 * (q11EdgeS004G038082P02AtanDown ^ 2)) = q11EdgeS004G038082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02AtanDown ^ 2) 2 q11EdgeS004G038082P02AtanP2 q11EdgeS004G038082P02AtanP3 q11EdgeS004G038082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e802fd283a154cc : q11EdgeS004G038082P02AtanP4 = N3.frac (116436698489145189703124935901445527162221738043296449423495777357262970793953176321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanP4_exact : (q11EdgeS004G038082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P02AtanP4 = N3.frac (116436698489145189703124935901445527162221738043296449423495777357262970793953176321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2e802fd283a154cc
  have hBridge2 : q11EdgeS004G038082P02AtanP3 = N3.frac (199327588231944877144272867299551410585621004318275407841388609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5f4ee1f8f675f9d7
  have hBridge3 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge10 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199327588231944877144272867299551410585621004318275407841388609 : Int) * (584147430478390104769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (116436698489145189703124935901445527162221738043296449423495777357262970793953176321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P02AtanP3 * (q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (116436698489145189703124935901445527162221738043296449423495777357262970793953176321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116436698489145189703124935901445527162221738043296449423495777357262970793953176321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (116436698489145189703124935901445527162221738043296449423495777357262970793953176321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P02AtanP3 * (q11EdgeS004G038082P02AtanDown ^ 2)) = q11EdgeS004G038082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02AtanDown ^ 2) 3 q11EdgeS004G038082P02AtanP3 q11EdgeS004G038082P02AtanP4 q11EdgeS004G038082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bbdd5869c3b2ff07 : q11EdgeS004G038082P02AtanP5 = N3.frac (68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanP5_exact : (q11EdgeS004G038082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P02AtanP5 = N3.frac (68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bbdd5869c3b2ff07
  have hBridge2 : q11EdgeS004G038082P02AtanP4 = N3.frac (116436698489145189703124935901445527162221738043296449423495777357262970793953176321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2e802fd283a154cc
  have hBridge3 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge10 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116436698489145189703124935901445527162221738043296449423495777357262970793953176321 : Int) * (584147430478390104769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P02AtanP4 * (q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P02AtanP4 * (q11EdgeS004G038082P02AtanDown ^ 2)) = q11EdgeS004G038082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02AtanDown ^ 2) 4 q11EdgeS004G038082P02AtanP4 q11EdgeS004G038082P02AtanP5 q11EdgeS004G038082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_59a58c1cae587bf0 : q11EdgeS004G038082P02AtanP6 = N3.frac (39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanP6_exact : (q11EdgeS004G038082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P02AtanP6 = N3.frac (39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59a58c1cae587bf0
  have hBridge2 : q11EdgeS004G038082P02AtanP5 = N3.frac (68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bbdd5869c3b2ff07
  have hBridge3 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24169142113 : Int) * (24169142113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (584147430478390104769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P02AtanDown ^ 2) = (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanDown) := pow_two q11EdgeS004G038082P02AtanDown
  have hBridge10 : (q11EdgeS004G038082P02AtanDown ^ 2) = N3.frac (584147430478390104769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68016198235821209851121525587074456069395956565806542180201901456929210803622938029452452161883519974849 : Int) * (584147430478390104769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P02AtanP5 * (q11EdgeS004G038082P02AtanDown ^ 2)) = N3.frac (39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P02AtanP5 * (q11EdgeS004G038082P02AtanDown ^ 2)) = q11EdgeS004G038082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P02AtanDown ^ 2) 5 q11EdgeS004G038082P02AtanP5 q11EdgeS004G038082P02AtanP6 q11EdgeS004G038082P02AtanP5_exact hBridge19
def q11EdgeS004G038082P02AtanSeries : QI := ⟨((202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407 : Rat) / (45045 * 2 ^ 494)), ((202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G038082P02AtanShifted : QI := ⟨((160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G038082P02AtanPositive : QI := ⟨((184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G038082P02AtanValue : QI := ⟨((115392912049 : Rat) / 137438953472), ((461571648197 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_71b2601a150b5078 : q11EdgeS004G038082P02AtanSeries.lo = N3.frac (202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3815cfd31b7c2554 : q11EdgeS004G038082P02AtanSeries.hi = N3.frac (202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanSeries_exact : atser q11EdgeS004G038082P02AtanRatio = q11EdgeS004G038082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P02AtanRatio q11EdgeS004G038082P02AtanDown q11EdgeS004G038082P02AtanUp q11EdgeS004G038082P02AtanH0 q11EdgeS004G038082P02AtanP6 q11EdgeS004G038082P02AtanSeries
    q11EdgeS004G038082P02AtanDown_exact q11EdgeS004G038082P02AtanUp_exact q11EdgeS004G038082P02AtanH0_exact q11EdgeS004G038082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P02AtanDown = N3.frac (24169142113) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G038082P02AtanUp = N3.frac (96676568453) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P02AtanH0 = N3.frac (8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9b3b1c9cb712021f
  have hBridge7 : q11EdgeS004G038082P02AtanP6 = N3.frac (39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59a58c1cae587bf0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (24169142113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24169142113 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24169142113 : Int) * (8511108516935233974964496495372834204756531007137679820670369771648163284874051837524480249874144962103859079479346053 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (205706191284972337157822799926156476814347938476401600942874521939223816667549862167257949275669959953451169557661676803262629989 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanH0) = N3.frac (205706191284972337157822799926156476814347938476401600942874521939223816667549862167257949275669959953451169557661676803262629989) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24169142113 : Int) * (39731487430363769874046903338799146249337212951549537087812702773750859498417952836315578246243555150089125657212517354954881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (960275966065335145372267717223010752463302031885344945434709373665413809273159400771442637949231792832857122625083855394383383592003553 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanP6) = N3.frac (960275966065335145372267717223010752463302031885344945434709373665413809273159400771442637949231792832857122625083855394383383592003553) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (960275966065335145372267717223010752463302031885344945434709373665413809273159400771442637949231792832857122625083855394383383592003553 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (960275966065335145372267717223010752463302031885344945434709373665413809273159400771442637949231792832857122625083855394383383592003553 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanP6) / (13 : Rat)) = N3.frac (960275966065335145372267717223010752463302031885344945434709373665413809273159400771442637949231792832857122625083855394383383592003553) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((205706191284972337157822799926156476814347938476401600942874521939223816667549862167257949275669959953451169557661676803262629989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (960275966065335145372267717223010752463302031885344945434709373665413809273159400771442637949231792832857122625083855394383383592003553 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanH0) - ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanP6) / (13 : Rat))) = N3.frac (202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((205706191284972337157822799926156476814347938476401600942874521939223816667549862167257949275669959953451169557661676803262629989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (960275966065335145372267717223010752463302031885344945434709373665413809273159400771442637949231792832857122625083855394383383592003553 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (202055364792931785589964851919407967501195588410605556653647817289106470170618263505630543845301032498636695416820277115948075446298787637021481983214697 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanH0) + ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanP6) / (13 : Rat))) = N3.frac (202055364792931785589964851919407967501195588410605556653647817289106470170618263505630543845301032498636695416820277115948075446298787637021481983214697) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96676568453 : Int) * 274877906944 - (24169142113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G038082P02AtanUp - q11EdgeS004G038082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((202055364792931785589964851919407967501195588410605556653647817289106470170618263505630543845301032498636695416820277115948075446298787637021481983214697 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanH0) + ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P02AtanUp - q11EdgeS004G038082P02AtanDown)) = N3.frac (202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082P02AtanSeries.lo = N3.frac (202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71b2601a150b5078
  have hBridge52 : q11EdgeS004G038082P02AtanSeries.hi = N3.frac (202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3815cfd31b7c2554
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanH0) - ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanP6) / (13 : Rat))) = q11EdgeS004G038082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanH0) + ((q11EdgeS004G038082P02AtanDown * q11EdgeS004G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P02AtanUp - q11EdgeS004G038082P02AtanDown)) = q11EdgeS004G038082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_289f476164fe75f9 : q11EdgeS004G038082P02AtanShifted.lo = N3.frac (160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_220eb1027f961dd6 : q11EdgeS004G038082P02AtanShifted.hi = N3.frac (160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanShifted_exact : atanS q11EdgeS004G038082P02AtanReduced = q11EdgeS004G038082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P02AtanReduced q11EdgeS004G038082P02AtanRatio q11EdgeS004G038082P02AtanIndex q11EdgeS004G038082P02AtanSeries q11EdgeS004G038082P02AtanShifted
    q11EdgeS004G038082P02AtanIndex_exact q11EdgeS004G038082P02AtanRatio_exact q11EdgeS004G038082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P02AtanSeries.lo = N3.frac (202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71b2601a150b5078
  have hBridge9 : q11EdgeS004G038082P02AtanSeries.hi = N3.frac (202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3815cfd31b7c2554
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (202055364792925130877520019146850537685915232946090985970566851848634607634658762187932280850653686401155707240495945416088283615180904560173189398592407 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G038082P02AtanSeries.lo) = N3.frac (160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (202055364795027174411462171112034802120479758922602982259546072778730772636032144896546896450499642154918390124704088174236348085339815869364582602703977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G038082P02AtanSeries.hi) = N3.frac (160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P02AtanShifted.lo = N3.frac (160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_289f476164fe75f9
  have hBridge21 : q11EdgeS004G038082P02AtanShifted.hi = N3.frac (160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_220eb1027f961dd6
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G038082P02AtanSeries.lo) = q11EdgeS004G038082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G038082P02AtanSeries.hi) = q11EdgeS004G038082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_32e9bbb9da81ceb1 : q11EdgeS004G038082P02AtanPositive.lo = N3.frac (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aab6dbd62920ea9a : q11EdgeS004G038082P02AtanPositive.hi = N3.frac (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P02AtanPositive_exact : atanP q11EdgeS004G038082P02AtanMagnitude = q11EdgeS004G038082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P02AtanMagnitude q11EdgeS004G038082P02AtanReduced q11EdgeS004G038082P02AtanShifted q11EdgeS004G038082P02AtanPositive
    q11EdgeS004G038082P02AtanReduced_exact q11EdgeS004G038082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P02AtanMagnitude = N3.frac (327703385854312850981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (1 : Int) * 293977863770000000000 < (327703385854312850981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33725522084312850980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082P02AtanShifted.lo = N3.frac (160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_289f476164fe75f9
  have hBridge24 : q11EdgeS004G038082P02AtanShifted.hi = N3.frac (160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_220eb1027f961dd6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (160657919310031939878091342292912124701648770739159238210194033801292835704057922984349765430390030004875292505493063496724753314264427386323762005357842968972892675609 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082P02AtanShifted.hi) = N3.frac (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (160657919309831473384842778875560171561230727315878571491850733010967783541753147041447162064537808555313087718509720298901679127258823674738271068744387721794089017831 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082P02AtanShifted.lo) = N3.frac (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082P02AtanPositive.lo = N3.frac (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_32e9bbb9da81ceb1
  have hBridge46 : q11EdgeS004G038082P02AtanPositive.hi = N3.frac (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aab6dbd62920ea9a
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082P02AtanShifted.hi) = q11EdgeS004G038082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082P02AtanShifted.lo) = q11EdgeS004G038082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082P02AtanValue_exact : atanI q11EdgeS004G038082P02AtanArgument = q11EdgeS004G038082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P02AtanArgument q11EdgeS004G038082P02AtanMagnitude q11EdgeS004G038082P02AtanPositive q11EdgeS004G038082P02AtanValue
    q11EdgeS004G038082P02AtanMagnitude_exact q11EdgeS004G038082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P02AtanArgument = N3.frac (327703385854312850981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (327703385854312850981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327703385854312850981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P02AtanPositive.lo = N3.frac (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_32e9bbb9da81ceb1
  have hBridge10 : q11EdgeS004G038082P02AtanPositive.hi = N3.frac (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aab6dbd62920ea9a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (923143296392 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11410471873375658576840790162266376300260246007658852073238966918134335513853586421851911023939398121820626377853838521008335981955774381269401687275036313280741113856 rfl
  have hInt13 : (184473432912835324422090651964439608400694204608060565091613940875086981337468836470386436745523532642924509708382186938303162155437639026350184792171242669304115257831 : Int) * 1099511627776 < ((923143296392 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 208306971015661638395946783612785461578561009205378062755590291279248273822296948513021820870584032879576880047714538554500185993784133136889724840724963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P02AtanPositive.lo) = N3.frac (923143296392) 1099511627776 := root129_rdn_cert (923143296392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((923143296394 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12108270498522255198793030001756471962180906015428773976663803247700121442403433972576485743258890545794465789785910556459506486580923665593557375044085240030480564223 rfl
  have hInt17 : (184473432913035790916437802596236748025976185900216490999351347941477218073917758704275953158056506767161083154838147291133223874571084623313218338663397454073714548249 : Int) * 1099511627776 ≤ (923143296394 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207609172390515041773994543773295365916640349197608140852165454949682487893747100962297246151264540455603040635782466519049015489158983852565569152955914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G038082P02AtanPositive.hi) = N3.frac (923143296394) 1099511627776 := root129_rup_cert (923143296394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P02AtanValue.lo = N3.frac (115392912049) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G038082P02AtanValue.hi = N3.frac (461571648197) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (923143296392 : Int) * 137438953472 = (115392912049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P02AtanPositive.lo) = q11EdgeS004G038082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (923143296394 : Int) * 549755813888 = (461571648197 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P02AtanPositive.hi) = q11EdgeS004G038082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P02 : EV := ⟨⟨((251588202541 : Rat) / 1099511627776), ((251588202545 : Rat) / 1099511627776)⟩, ⟨((244090473567 : Rat) / 549755813888), ((488180947135 : Rat) / 1099511627776)⟩, ⟨((115392912049 : Rat) / 137438953472), ((461571648197 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G038082P02AtU_exact : edge q11EdgeS004G038082P02U q11EdgeS004G038082Y = q11EdgeS004G038082P02 := by
  refine q11Edge082_exact q11EdgeS004G038082P02U q11EdgeS004G038082Y q11EdgeS004G038082P02LogArgument q11EdgeS004G038082P02AtanArgument q11EdgeS004G038082P02LogValue q11EdgeS004G038082P02AtanValue q11EdgeS004G038082P02
    q11EdgeS004G038082P02LogArgument_exact q11EdgeS004G038082P02AtanArgument_exact q11EdgeS004G038082P02LogValue_exact q11EdgeS004G038082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P02U = N3.frac (327703385854312850981) (282400206314498845000) := rfl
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
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (327703385854312850981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327703385854312850981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P02LogValue.lo = N3.frac (244090473567) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G038082P02LogValue.hi = N3.frac (488180947135) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (244090473567 : Int) * (549755813888 : Int) = (244090473567 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.lo) = N3.frac (244090473567) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (488180947135 : Int) * (1099511627776 : Int) = (488180947135 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.hi) = N3.frac (488180947135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P02AtanValue.lo = N3.frac (115392912049) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G038082P02AtanValue.hi = N3.frac (461571648197) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((244090473567 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-305665340321 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.lo) - (1 : Rat)) = N3.frac (-305665340321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (327703385854312850981 : Int) * (-305665340321 : Int) * (155251155264566429427810959360000 : Int) = (-100167566961502514920711123704901 : Int) * 282400206314498845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.lo) - (1 : Rat))) = N3.frac (-100167566961502514920711123704901) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (60644982525221261495238656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (115392912049 : Int) * (60644982525221261495238656 : Int) = (53004627778694552444890625 : Int) * 56480041262899769 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P02AtanValue.lo) = N3.frac (53004627778694552444890625) (60644982525221261495238656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (60644982525221261495238656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-100167566961502514920711123704901 : Int) * 60644982525221261495238656 + (53004627778694552444890625 : Int) * 155251155264566429427810959360000) * (155251155264566429427810959360000 : Int) = (35524280151955539338208876295099 : Int) * 155251155264566429427810959360000 * 60644982525221261495238656 := rfl
  have hBridge57 : ((q11EdgeS004G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P02AtanValue.lo)) = N3.frac (35524280151955539338208876295099) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((488180947135 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-611330680641 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.hi) - (1 : Rat)) = N3.frac (-611330680641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (327703385854312850981 : Int) * (-611330680641 : Int) * (310502310529132858855621918720000 : Int) = (-200335133922677326455567934558821 : Int) * 282400206314498845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.hi) - (1 : Rat))) = N3.frac (-200335133922677326455567934558821) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (461571648197 : Int) * (242579930100885045980954624 : Int) = (212018511115237550191703125 : Int) * 56480041262899769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P02AtanValue.hi) = N3.frac (212018511115237550191703125) (242579930100885045980954624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-200335133922677326455567934558821 : Int) * 242579930100885045980954624 + (212018511115237550191703125 : Int) * 310502310529132858855621918720000) * (310502310529132858855621918720000 : Int) = (71048560304826737789812065441179 : Int) * 310502310529132858855621918720000 * 242579930100885045980954624 := rfl
  have hBridge77 : ((q11EdgeS004G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P02AtanValue.hi)) = N3.frac (71048560304826737789812065441179) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (155251155264566429427810959360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (251588202541 : Int) * 155251155264566429427810959360000 ≤ (35524280151955539338208876295099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306399900756985792921887309824 rfl
  have hInt80 : (35524280151955539338208876295099 : Int) * 1099511627776 < ((251588202541 : Int)+1) * 155251155264566429427810959360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133944755363809443634889072050175 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P02AtanValue.lo))) = N3.frac (251588202541) 1099511627776 := root129_rdn_cert (251588202541 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (310502310529132858855621918720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((251588202545 : Int)-1) * 310502310529132858855621918720000 < (71048560304826737789812065441179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117883710470225282342092646907903 rfl
  have hInt84 : (71048560304826737789812065441179 : Int) * 1099511627776 ≤ (251588202545 : Int) * 310502310529132858855621918720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192618600058907576513529271812096 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P02AtanValue.hi))) = N3.frac (251588202545) 1099511627776 := root129_rup_cert (251588202545 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P02.g.lo = N3.frac (251588202541) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (251588202541 : Int) * 1099511627776 = (251588202541 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P02AtanValue.lo))) = q11EdgeS004G038082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P02.g.hi = N3.frac (251588202545) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (251588202545 : Int) * 1099511627776 = (251588202545 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P02AtanValue.hi))) = q11EdgeS004G038082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P02.l.lo = N3.frac (244090473567) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (244090473567 : Int) * 549755813888 = (244090473567 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.lo) = q11EdgeS004G038082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P02.l.hi = N3.frac (488180947135) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (488180947135 : Int) * 1099511627776 = (488180947135 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P02LogValue.hi) = q11EdgeS004G038082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P02.a.lo = N3.frac (115392912049) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (115392912049 : Int) * 137438953472 = (115392912049 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G038082P02AtanValue.lo = q11EdgeS004G038082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P02.a.hi = N3.frac (461571648197) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (461571648197 : Int) * 549755813888 = (461571648197 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G038082P02AtanValue.hi = q11EdgeS004G038082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P02_exact : edge (q11EdgeS004G038082X - pinnedEdge 2) q11EdgeS004G038082Y = q11EdgeS004G038082P02 := by
  rw [q11EdgeS004G038082P02U_exact]
  exact q11EdgeS004G038082P02AtU_exact

end Li2Lean.P0.Q11Data
end
