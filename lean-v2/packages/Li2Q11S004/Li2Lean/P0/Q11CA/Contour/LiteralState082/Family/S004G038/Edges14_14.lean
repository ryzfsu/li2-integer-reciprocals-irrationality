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
def q11EdgeS004G038082E0U : Rat := ((468903489011562273481 : Rat) / 282400206314498845000)
def q11EdgeS004G038082E0LogArgument : Rat := ((306293466393988980365059836586049435857361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082E0AtanArgument : Rat := ((468903489011562273481 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082E0U_exact : q11EdgeS004G038082X = q11EdgeS004G038082E0U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082E0U = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468903489011562273481 : Int) * 282400206314498845000 = (468903489011562273481 : Int) * 282400206314498845000 := rfl
  have hBridge6 : q11EdgeS004G038082X = q11EdgeS004G038082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G038082E0LogArgument_exact : q11EdgeS004G038082E0U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082E0LogArgument := by
  have hBridge1 : q11EdgeS004G038082E0U = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468903489011562273481 : Int) * (468903489011562273481 : Int) * (79749876526471513328433663506334025000000 : Int) = (219870482007216301752159836586049435857361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082E0U * q11EdgeS004G038082E0U) = N3.frac (219870482007216301752159836586049435857361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0U ^ 2) = (q11EdgeS004G038082E0U * q11EdgeS004G038082E0U) := pow_two q11EdgeS004G038082E0U
  have hBridge8 : (q11EdgeS004G038082E0U ^ 2) = N3.frac (219870482007216301752159836586049435857361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((219870482007216301752159836586049435857361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (306293466393988980365059836586049435857361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082E0U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (306293466393988980365059836586049435857361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082E0LogArgument = N3.frac (306293466393988980365059836586049435857361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306293466393988980365059836586049435857361 : Int) * 79749876526471513328433663506334025000000 = (306293466393988980365059836586049435857361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082E0U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082E0AtanArgument_exact : q11EdgeS004G038082E0U / q11EdgeS004G038082Y = q11EdgeS004G038082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G038082E0U = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (468903489011562273481 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (468903489011562273481 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082E0U / q11EdgeS004G038082Y) = N3.frac (468903489011562273481) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082E0AtanArgument = N3.frac (468903489011562273481) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (468903489011562273481 : Int) * 293977863770000000000 = (468903489011562273481 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082E0U / q11EdgeS004G038082Y) = q11EdgeS004G038082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082E0LogK : Int := 2
def q11EdgeS004G038082E0LogDown : Rat := ((32991158819 : Rat) / 34359738368)
def q11EdgeS004G038082E0LogUp : Rat := ((1055717082209 : Rat) / 1099511627776)
def q11EdgeS004G038082E0LogY : Rat := ((-1368579549 : Rat) / 67350897187)
theorem q11EdgeS004G038082E0LogK_exact : logRed q11EdgeS004G038082E0LogArgument = q11EdgeS004G038082E0LogK := by
  have hBridge1 : q11EdgeS004G038082E0LogArgument = N3.frac (306293466393988980365059836586049435857361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38184975806321216662824548798653840383759 : Int) * 306293466393988980365059836586049435857361 + (146656134320239606011624090358861666360537 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082E0LogArgument.num = (306293466393988980365059836586049435857361 : Int) ∧ q11EdgeS004G038082E0LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (-38184975806321216662824548798653840383759) (146656134320239606011624090358861666360537) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 306293466393988980365059836586049435857361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (306293466393988980365059836586049435857361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 306293466393988980365059836586049435857361 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (306293466393988980365059836586049435857361 : Int) * 1 * (318999506105886053313734654025336100000000 : Int) = (306293466393988980365059836586049435857361 : Int) * 79749876526471513328433663506334025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082E0LogArgument / pow2z (2 : Int)) = N3.frac (306293466393988980365059836586049435857361) (318999506105886053313734654025336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (306293466393988980365059836586049435857361 : Int) * 3 ≤ (4 : Int) * 318999506105886053313734654025336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357117625241577272159759106343196092427917 rfl
  have hBridge42 : (q11EdgeS004G038082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (318999506105886053313734654025336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318999506105886053313734654025336099999999 rfl
  have hInt45 : (2 : Int) * 318999506105886053313734654025336100000000 ≤ (306293466393988980365059836586049435857361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280881386970194834467710201707476107572083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G038082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 306293466393988980365059836586049435857361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G038082E0LogDown_exact : rdn (q11EdgeS004G038082E0LogArgument / pow2z q11EdgeS004G038082E0LogK) = q11EdgeS004G038082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G038082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogArgument = N3.frac (306293466393988980365059836586049435857361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318999506105886053313734654025336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (306293466393988980365059836586049435857361 : Int) * 1 * (318999506105886053313734654025336100000000 : Int) = (306293466393988980365059836586049435857361 : Int) * 79749876526471513328433663506334025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E0LogArgument / pow2z q11EdgeS004G038082E0LogK) = N3.frac (306293466393988980365059836586049435857361) (318999506105886053313734654025336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (318999506105886053313734654025336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1055717082208 : Int) * 318999506105886053313734654025336100000000 ≤ (306293466393988980365059836586049435857361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109272244096765081203584314203386461659136 rfl
  have hInt18 : (306293466393988980365059836586049435857361 : Int) * 1099511627776 < ((1055717082208 : Int)+1) * 318999506105886053313734654025336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209727262009120972110150339821949638340863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082E0LogArgument / pow2z q11EdgeS004G038082E0LogK)) = N3.frac (1055717082208) 1099511627776 := root129_rdn_cert (1055717082208 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082E0LogDown = N3.frac (32991158819) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1055717082208 : Int) * 34359738368 = (32991158819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082E0LogArgument / pow2z q11EdgeS004G038082E0LogK)) = q11EdgeS004G038082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082E0LogUp_exact : rup (q11EdgeS004G038082E0LogArgument / pow2z q11EdgeS004G038082E0LogK) = q11EdgeS004G038082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G038082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogArgument = N3.frac (306293466393988980365059836586049435857361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318999506105886053313734654025336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (306293466393988980365059836586049435857361 : Int) * 1 * (318999506105886053313734654025336100000000 : Int) = (306293466393988980365059836586049435857361 : Int) * 79749876526471513328433663506334025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E0LogArgument / pow2z q11EdgeS004G038082E0LogK) = N3.frac (306293466393988980365059836586049435857361) (318999506105886053313734654025336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (318999506105886053313734654025336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1055717082209 : Int)-1) * 318999506105886053313734654025336100000000 < (306293466393988980365059836586049435857361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109272244096765081203584314203386461659135 rfl
  have hInt18 : (306293466393988980365059836586049435857361 : Int) * 1099511627776 ≤ (1055717082209 : Int) * 318999506105886053313734654025336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209727262009120972110150339821949638340864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082E0LogArgument / pow2z q11EdgeS004G038082E0LogK)) = N3.frac (1055717082209) 1099511627776 := root129_rup_cert (1055717082209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082E0LogUp = N3.frac (1055717082209) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1055717082209 : Int) * 1099511627776 = (1055717082209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082E0LogArgument / pow2z q11EdgeS004G038082E0LogK)) = q11EdgeS004G038082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082E0LogY_exact : logCoordinate q11EdgeS004G038082E0LogDown = q11EdgeS004G038082E0LogY := by
  have hBridge1 : q11EdgeS004G038082E0LogDown = N3.frac (32991158819) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((32991158819 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-1368579549 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082E0LogDown - (1 : Rat)) = N3.frac (-1368579549) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((32991158819 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (67350897187 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082E0LogDown + (1 : Rat)) = N3.frac (67350897187) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1368579549 : Int) * 34359738368 * (67350897187 : Int) = (-1368579549 : Int) * 34359738368 * (67350897187 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082E0LogDown - (1 : Rat)) / (q11EdgeS004G038082E0LogDown + (1 : Rat))) = N3.frac (-1368579549) (67350897187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082E0LogDown = ((q11EdgeS004G038082E0LogDown - (1 : Rat)) / (q11EdgeS004G038082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082E0LogDown = N3.frac (-1368579549) (67350897187) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt23 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1368579549 : Int) * 67350897187 = (-1368579549 : Int) * 67350897187 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082E0LogDown = q11EdgeS004G038082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082E0LogH0 : Rat := ((105646795495539448045752328260064420505190142821351525296520576609108267399176481833614156518185721225065031604 : Rat) / 105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695)
def q11EdgeS004G038082E0LogH1 : Rat := ((23292568699484115133773259606978899329861641922635911865831507975706840315334206966647927 : Rat) / 69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965)
def q11EdgeS004G038082E0LogH2 : Rat := ((1027025218953349636968746234895163995951640403096146164622269009824 : Rat) / 5133611530222350375435583221080619714648088570005823941120767206495)
def q11EdgeS004G038082E0LogH3 : Rat := ((32345039460563499467262184809935889953116705 : Rat) / 226342561598237951795096115767630676901144571)
def q11EdgeS004G038082E0LogH4 : Rat := ((49914433960669759033268 : Rat) / 449078191837490606783931)
def q11EdgeS004G038082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082E0LogP1 : Rat := ((1873009981941043401 : Rat) / 4536143351893844512969)
def q11EdgeS004G038082E0LogP2 : Rat := ((3508166392450787727139933444565646801 : Rat) / 20576596508930722890463283251602788809194961)
def q11EdgeS004G038082E0LogP3 : Rat := ((6570830671370425297471189933223989639581422014377810201 : Rat) / 93338391458588188644283331292374903902692519454651344384013949209)
def q11EdgeS004G038082E0LogP4 : Rat := ((12307231437121174372759971157623981377854662200323229600222981591481533601 : Rat) / 423396323891340012820511166413121987982540346443915214270458454798287101099020907791521)
def q11EdgeS004G038082E0LogP5 : Rat := ((23051567331786572435103468076357926380512293183565847868070599628721881967068046589580817001 : Rat) / 1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849)
def q11EdgeS004G038082E0LogP6 : Rat := ((43175815711822314053013202005195885624633519760442006727395727102468735580144141657868165410093070175979660401 : Rat) / 8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681)
theorem q11EdgeS004G038082E0LogH6_exact : hsum (q11EdgeS004G038082E0LogY ^ 2) 6 0 = q11EdgeS004G038082E0LogH6 := by
  have hBridge1 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt2 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge6 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge8 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082E0LogH5_exact : hsum (q11EdgeS004G038082E0LogY ^ 2) 5 1 = q11EdgeS004G038082E0LogH5 := by
  have hBridge1 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt2 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge6 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge8 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1873009981941043401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4536143351893844512969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH6)) = q11EdgeS004G038082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 5 0 q11EdgeS004G038082E0LogH6 q11EdgeS004G038082E0LogH5 q11EdgeS004G038082E0LogH6_exact hBridge32
theorem q11EdgeS004G038082E0LogH4_exact : hsum (q11EdgeS004G038082E0LogY ^ 2) 4 2 = q11EdgeS004G038082E0LogH4 := by
  have hBridge1 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt2 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge6 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge8 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogH4 = N3.frac (49914433960669759033268) (449078191837490606783931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49897576870832289642659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1873009981941043401 : Int) * (1 : Int) * (49897576870832289642659 : Int) = (1873009981941043401 : Int) * 4536143351893844512969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH5) = N3.frac (1873009981941043401) (49897576870832289642659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49897576870832289642659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (449078191837490606783931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49897576870832289642659 + (1873009981941043401 : Int) * 9) * (449078191837490606783931 : Int) = (49914433960669759033268 : Int) * 9 * 49897576870832289642659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH5)) = N3.frac (49914433960669759033268) (449078191837490606783931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (449078191837490606783931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (449078191837490606783931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49914433960669759033268 : Int) * 449078191837490606783931 = (49914433960669759033268 : Int) * 449078191837490606783931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH5)) = q11EdgeS004G038082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 4 1 q11EdgeS004G038082E0LogH5 q11EdgeS004G038082E0LogH4 q11EdgeS004G038082E0LogH5_exact hBridge32
theorem q11EdgeS004G038082E0LogH3_exact : hsum (q11EdgeS004G038082E0LogY ^ 2) 3 3 = q11EdgeS004G038082E0LogH3 := by
  have hBridge1 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt2 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge6 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge8 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogH3 = N3.frac (32345039460563499467262184809935889953116705) (226342561598237951795096115767630676901144571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E0LogH4 = N3.frac (49914433960669759033268) (449078191837490606783931) := rfl
  have hInt19 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (449078191837490606783931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226342561598237951795096115767630676901144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1873009981941043401 : Int) * (49914433960669759033268 : Int) * (226342561598237951795096115767630676901144571 : Int) = (10387803672363496534168271702936110096052 : Int) * 4536143351893844512969 * 449078191837490606783931 := rfl
  have hBridge23 : ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH4) = N3.frac (10387803672363496534168271702936110096052) (226342561598237951795096115767630676901144571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226342561598237951795096115767630676901144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226342561598237951795096115767630676901144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226342561598237951795096115767630676901144571 + (10387803672363496534168271702936110096052 : Int) * 7) * (226342561598237951795096115767630676901144571 : Int) = (32345039460563499467262184809935889953116705 : Int) * 7 * 226342561598237951795096115767630676901144571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH4)) = N3.frac (32345039460563499467262184809935889953116705) (226342561598237951795096115767630676901144571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226342561598237951795096115767630676901144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226342561598237951795096115767630676901144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32345039460563499467262184809935889953116705 : Int) * 226342561598237951795096115767630676901144571 = (32345039460563499467262184809935889953116705 : Int) * 226342561598237951795096115767630676901144571 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH4)) = q11EdgeS004G038082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 3 2 q11EdgeS004G038082E0LogH4 q11EdgeS004G038082E0LogH3 q11EdgeS004G038082E0LogH4_exact hBridge32
theorem q11EdgeS004G038082E0LogH2_exact : hsum (q11EdgeS004G038082E0LogY ^ 2) 2 4 = q11EdgeS004G038082E0LogH2 := by
  have hBridge1 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt2 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge6 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge8 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogH2 = N3.frac (1027025218953349636968746234895163995951640403096146164622269009824) (5133611530222350375435583221080619714648088570005823941120767206495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E0LogH3 = N3.frac (32345039460563499467262184809935889953116705) (226342561598237951795096115767630676901144571) := rfl
  have hInt19 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (226342561598237951795096115767630676901144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1026722306044470075087116644216123942929617714001164788224153441299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1873009981941043401 : Int) * (32345039460563499467262184809935889953116705 : Int) * (1026722306044470075087116644216123942929617714001164788224153441299 : Int) = (60582581775912376325918135808010604404537818996275279623113705 : Int) * 4536143351893844512969 * 226342561598237951795096115767630676901144571 := rfl
  have hBridge23 : ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH3) = N3.frac (60582581775912376325918135808010604404537818996275279623113705) (1026722306044470075087116644216123942929617714001164788224153441299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1026722306044470075087116644216123942929617714001164788224153441299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5133611530222350375435583221080619714648088570005823941120767206495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1026722306044470075087116644216123942929617714001164788224153441299 + (60582581775912376325918135808010604404537818996275279623113705 : Int) * 5) * (5133611530222350375435583221080619714648088570005823941120767206495 : Int) = (1027025218953349636968746234895163995951640403096146164622269009824 : Int) * 5 * 1026722306044470075087116644216123942929617714001164788224153441299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH3)) = N3.frac (1027025218953349636968746234895163995951640403096146164622269009824) (5133611530222350375435583221080619714648088570005823941120767206495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5133611530222350375435583221080619714648088570005823941120767206495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5133611530222350375435583221080619714648088570005823941120767206495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1027025218953349636968746234895163995951640403096146164622269009824 : Int) * 5133611530222350375435583221080619714648088570005823941120767206495 = (1027025218953349636968746234895163995951640403096146164622269009824 : Int) * 5133611530222350375435583221080619714648088570005823941120767206495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH3)) = q11EdgeS004G038082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 2 3 q11EdgeS004G038082E0LogH3 q11EdgeS004G038082E0LogH2 q11EdgeS004G038082E0LogH3_exact hBridge32
theorem q11EdgeS004G038082E0LogH1_exact : hsum (q11EdgeS004G038082E0LogY ^ 2) 1 5 = q11EdgeS004G038082E0LogH1 := by
  have hBridge1 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt2 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge6 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge8 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogH1 = N3.frac (23292568699484115133773259606978899329861641922635911865831507975706840315334206966647927) (69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E0LogH2 = N3.frac (1027025218953349636968746234895163995951640403096146164622269009824) (5133611530222350375435583221080619714648088570005823941120767206495) := rfl
  have hInt19 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5133611530222350375435583221080619714648088570005823941120767206495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23286797814023700705128114152721709339039719054415336784875215013905790560446149928533655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1873009981941043401 : Int) * (1027025218953349636968746234895163995951640403096146164622269009824 : Int) * (23286797814023700705128114152721709339039719054415336784875215013905790560446149928533655 : Int) = (1923628486804809548381818085729996940640956073525026985430987267016584962685679371424 : Int) * 4536143351893844512969 * 5133611530222350375435583221080619714648088570005823941120767206495 := rfl
  have hBridge23 : ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH2) = N3.frac (1923628486804809548381818085729996940640956073525026985430987267016584962685679371424) (23286797814023700705128114152721709339039719054415336784875215013905790560446149928533655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23286797814023700705128114152721709339039719054415336784875215013905790560446149928533655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23286797814023700705128114152721709339039719054415336784875215013905790560446149928533655 + (1923628486804809548381818085729996940640956073525026985430987267016584962685679371424 : Int) * 3) * (69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965 : Int) = (23292568699484115133773259606978899329861641922635911865831507975706840315334206966647927 : Int) * 3 * 23286797814023700705128114152721709339039719054415336784875215013905790560446149928533655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH2)) = N3.frac (23292568699484115133773259606978899329861641922635911865831507975706840315334206966647927) (69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23292568699484115133773259606978899329861641922635911865831507975706840315334206966647927 : Int) * 69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965 = (23292568699484115133773259606978899329861641922635911865831507975706840315334206966647927 : Int) * 69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH2)) = q11EdgeS004G038082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 1 4 q11EdgeS004G038082E0LogH2 q11EdgeS004G038082E0LogH1 q11EdgeS004G038082E0LogH2_exact hBridge32
theorem q11EdgeS004G038082E0LogH0_exact : hsum (q11EdgeS004G038082E0LogY ^ 2) 0 6 = q11EdgeS004G038082E0LogH0 := by
  have hBridge1 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt2 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge6 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge8 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E0LogH0 = N3.frac (105646795495539448045752328260064420505190142821351525296520576609108267399176481833614156518185721225065031604) (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E0LogH1 = N3.frac (23292568699484115133773259606978899329861641922635911865831507975706840315334206966647927) (69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965) := rfl
  have hInt19 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1873009981941043401 : Int) * (23292568699484115133773259606978899329861641922635911865831507975706840315334206966647927 : Int) * (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 : Int) = (14542404559727085087833048028579057961544137810251571042686741563246118466337315796185771986497215264559909 : Int) * 4536143351893844512969 * 69860393442071102115384342458165128017119157163246010354625645041717371681338449785600965 := rfl
  have hBridge23 : ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH1) = N3.frac (14542404559727085087833048028579057961544137810251571042686741563246118466337315796185771986497215264559909) (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 + (14542404559727085087833048028579057961544137810251571042686741563246118466337315796185771986497215264559909 : Int) * 1) * (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 : Int) = (105646795495539448045752328260064420505190142821351525296520576609108267399176481833614156518185721225065031604 : Int) * 1 * 105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH1)) = N3.frac (105646795495539448045752328260064420505190142821351525296520576609108267399176481833614156518185721225065031604) (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105646795495539448045752328260064420505190142821351525296520576609108267399176481833614156518185721225065031604 : Int) * 105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 = (105646795495539448045752328260064420505190142821351525296520576609108267399176481833614156518185721225065031604 : Int) * 105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082E0LogY ^ 2) * q11EdgeS004G038082E0LogH1)) = q11EdgeS004G038082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 0 5 q11EdgeS004G038082E0LogH1 q11EdgeS004G038082E0LogH0 q11EdgeS004G038082E0LogH1_exact hBridge32
theorem q11EdgeS004G038082E0LogP0_exact : (q11EdgeS004G038082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082E0LogP0 := by
  have hBridge1 : q11EdgeS004G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082E0LogP1_exact : (q11EdgeS004G038082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082E0LogP1 := by
  have hBridge1 : q11EdgeS004G038082E0LogP1 = N3.frac (1873009981941043401) (4536143351893844512969) := rfl
  have hBridge2 : q11EdgeS004G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt4 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge8 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge10 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1873009981941043401 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 1 * 4536143351893844512969 := rfl
  have hBridge15 : (q11EdgeS004G038082E0LogP0 * (q11EdgeS004G038082E0LogY ^ 2)) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873009981941043401 : Int) * 4536143351893844512969 = (1873009981941043401 : Int) * 4536143351893844512969 := rfl
  have hBridge19 : (q11EdgeS004G038082E0LogP0 * (q11EdgeS004G038082E0LogY ^ 2)) = q11EdgeS004G038082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 0 q11EdgeS004G038082E0LogP0 q11EdgeS004G038082E0LogP1 q11EdgeS004G038082E0LogP0_exact hBridge19
theorem q11EdgeS004G038082E0LogP2_exact : (q11EdgeS004G038082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082E0LogP2 := by
  have hBridge1 : q11EdgeS004G038082E0LogP2 = N3.frac (3508166392450787727139933444565646801) (20576596508930722890463283251602788809194961) := rfl
  have hBridge2 : q11EdgeS004G038082E0LogP1 = N3.frac (1873009981941043401) (4536143351893844512969) := rfl
  have hBridge3 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt4 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge8 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge10 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge9.trans hBridge8
  have hInt11 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20576596508930722890463283251602788809194961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1873009981941043401 : Int) * (1873009981941043401 : Int) * (20576596508930722890463283251602788809194961 : Int) = (3508166392450787727139933444565646801 : Int) * 4536143351893844512969 * 4536143351893844512969 := rfl
  have hBridge15 : (q11EdgeS004G038082E0LogP1 * (q11EdgeS004G038082E0LogY ^ 2)) = N3.frac (3508166392450787727139933444565646801) (20576596508930722890463283251602788809194961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20576596508930722890463283251602788809194961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20576596508930722890463283251602788809194961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3508166392450787727139933444565646801 : Int) * 20576596508930722890463283251602788809194961 = (3508166392450787727139933444565646801 : Int) * 20576596508930722890463283251602788809194961 := rfl
  have hBridge19 : (q11EdgeS004G038082E0LogP1 * (q11EdgeS004G038082E0LogY ^ 2)) = q11EdgeS004G038082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 1 q11EdgeS004G038082E0LogP1 q11EdgeS004G038082E0LogP2 q11EdgeS004G038082E0LogP1_exact hBridge19
theorem q11EdgeS004G038082E0LogP3_exact : (q11EdgeS004G038082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082E0LogP3 := by
  have hBridge1 : q11EdgeS004G038082E0LogP3 = N3.frac (6570830671370425297471189933223989639581422014377810201) (93338391458588188644283331292374903902692519454651344384013949209) := rfl
  have hBridge2 : q11EdgeS004G038082E0LogP2 = N3.frac (3508166392450787727139933444565646801) (20576596508930722890463283251602788809194961) := rfl
  have hBridge3 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt4 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge8 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge10 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge9.trans hBridge8
  have hInt11 : (20576596508930722890463283251602788809194961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93338391458588188644283331292374903902692519454651344384013949209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3508166392450787727139933444565646801 : Int) * (1873009981941043401 : Int) * (93338391458588188644283331292374903902692519454651344384013949209 : Int) = (6570830671370425297471189933223989639581422014377810201 : Int) * 20576596508930722890463283251602788809194961 * 4536143351893844512969 := rfl
  have hBridge15 : (q11EdgeS004G038082E0LogP2 * (q11EdgeS004G038082E0LogY ^ 2)) = N3.frac (6570830671370425297471189933223989639581422014377810201) (93338391458588188644283331292374903902692519454651344384013949209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93338391458588188644283331292374903902692519454651344384013949209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93338391458588188644283331292374903902692519454651344384013949209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6570830671370425297471189933223989639581422014377810201 : Int) * 93338391458588188644283331292374903902692519454651344384013949209 = (6570830671370425297471189933223989639581422014377810201 : Int) * 93338391458588188644283331292374903902692519454651344384013949209 := rfl
  have hBridge19 : (q11EdgeS004G038082E0LogP2 * (q11EdgeS004G038082E0LogY ^ 2)) = q11EdgeS004G038082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 2 q11EdgeS004G038082E0LogP2 q11EdgeS004G038082E0LogP3 q11EdgeS004G038082E0LogP2_exact hBridge19
theorem q11EdgeS004G038082E0LogP4_exact : (q11EdgeS004G038082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082E0LogP4 := by
  have hBridge1 : q11EdgeS004G038082E0LogP4 = N3.frac (12307231437121174372759971157623981377854662200323229600222981591481533601) (423396323891340012820511166413121987982540346443915214270458454798287101099020907791521) := rfl
  have hBridge2 : q11EdgeS004G038082E0LogP3 = N3.frac (6570830671370425297471189933223989639581422014377810201) (93338391458588188644283331292374903902692519454651344384013949209) := rfl
  have hBridge3 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt4 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge8 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge10 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge9.trans hBridge8
  have hInt11 : (93338391458588188644283331292374903902692519454651344384013949209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (423396323891340012820511166413121987982540346443915214270458454798287101099020907791521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6570830671370425297471189933223989639581422014377810201 : Int) * (1873009981941043401 : Int) * (423396323891340012820511166413121987982540346443915214270458454798287101099020907791521 : Int) = (12307231437121174372759971157623981377854662200323229600222981591481533601 : Int) * 93338391458588188644283331292374903902692519454651344384013949209 * 4536143351893844512969 := rfl
  have hBridge15 : (q11EdgeS004G038082E0LogP3 * (q11EdgeS004G038082E0LogY ^ 2)) = N3.frac (12307231437121174372759971157623981377854662200323229600222981591481533601) (423396323891340012820511166413121987982540346443915214270458454798287101099020907791521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (423396323891340012820511166413121987982540346443915214270458454798287101099020907791521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (423396323891340012820511166413121987982540346443915214270458454798287101099020907791521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12307231437121174372759971157623981377854662200323229600222981591481533601 : Int) * 423396323891340012820511166413121987982540346443915214270458454798287101099020907791521 = (12307231437121174372759971157623981377854662200323229600222981591481533601 : Int) * 423396323891340012820511166413121987982540346443915214270458454798287101099020907791521 := rfl
  have hBridge19 : (q11EdgeS004G038082E0LogP3 * (q11EdgeS004G038082E0LogY ^ 2)) = q11EdgeS004G038082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 3 q11EdgeS004G038082E0LogP3 q11EdgeS004G038082E0LogP4 q11EdgeS004G038082E0LogP3_exact hBridge19
theorem q11EdgeS004G038082E0LogP5_exact : (q11EdgeS004G038082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082E0LogP5 := by
  have hBridge1 : q11EdgeS004G038082E0LogP5 = N3.frac (23051567331786572435103468076357926380512293183565847868070599628721881967068046589580817001) (1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849) := rfl
  have hBridge2 : q11EdgeS004G038082E0LogP4 = N3.frac (12307231437121174372759971157623981377854662200323229600222981591481533601) (423396323891340012820511166413121987982540346443915214270458454798287101099020907791521) := rfl
  have hBridge3 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt4 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge8 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge10 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge9.trans hBridge8
  have hInt11 : (423396323891340012820511166413121987982540346443915214270458454798287101099020907791521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12307231437121174372759971157623981377854662200323229600222981591481533601 : Int) * (1873009981941043401 : Int) * (1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849 : Int) = (23051567331786572435103468076357926380512293183565847868070599628721881967068046589580817001 : Int) * 423396323891340012820511166413121987982540346443915214270458454798287101099020907791521 * 4536143351893844512969 := rfl
  have hBridge15 : (q11EdgeS004G038082E0LogP4 * (q11EdgeS004G038082E0LogY ^ 2)) = N3.frac (23051567331786572435103468076357926380512293183565847868070599628721881967068046589580817001) (1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23051567331786572435103468076357926380512293183565847868070599628721881967068046589580817001 : Int) * 1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849 = (23051567331786572435103468076357926380512293183565847868070599628721881967068046589580817001 : Int) * 1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849 := rfl
  have hBridge19 : (q11EdgeS004G038082E0LogP4 * (q11EdgeS004G038082E0LogY ^ 2)) = q11EdgeS004G038082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 4 q11EdgeS004G038082E0LogP4 q11EdgeS004G038082E0LogP5 q11EdgeS004G038082E0LogP4_exact hBridge19
theorem q11EdgeS004G038082E0LogP6_exact : (q11EdgeS004G038082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082E0LogP6 := by
  have hBridge1 : q11EdgeS004G038082E0LogP6 = N3.frac (43175815711822314053013202005195885624633519760442006727395727102468735580144141657868165410093070175979660401) (8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681) := rfl
  have hBridge2 : q11EdgeS004G038082E0LogP5 = N3.frac (23051567331786572435103468076357926380512293183565847868070599628721881967068046589580817001) (1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849) := rfl
  have hBridge3 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hInt4 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge8 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge10 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge9.trans hBridge8
  have hInt11 : (1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23051567331786572435103468076357926380512293183565847868070599628721881967068046589580817001 : Int) * (1873009981941043401 : Int) * (8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681 : Int) = (43175815711822314053013202005195885624633519760442006727395727102468735580144141657868165410093070175979660401 : Int) * 1920586419835994926557536276582469844495065430609841340463234361228091296012911718505781286294531345632735849 * 4536143351893844512969 := rfl
  have hBridge15 : (q11EdgeS004G038082E0LogP5 * (q11EdgeS004G038082E0LogY ^ 2)) = N3.frac (43175815711822314053013202005195885624633519760442006727395727102468735580144141657868165410093070175979660401) (8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43175815711822314053013202005195885624633519760442006727395727102468735580144141657868165410093070175979660401 : Int) * 8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681 = (43175815711822314053013202005195885624633519760442006727395727102468735580144141657868165410093070175979660401 : Int) * 8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681 := rfl
  have hBridge19 : (q11EdgeS004G038082E0LogP5 * (q11EdgeS004G038082E0LogY ^ 2)) = q11EdgeS004G038082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0LogY ^ 2) 5 q11EdgeS004G038082E0LogP5 q11EdgeS004G038082E0LogP6 q11EdgeS004G038082E0LogP5_exact hBridge19
def q11EdgeS004G038082E0LogPositive : QI := ⟨((184944520133 : Rat) / 137438953472), ((739778080533 : Rat) / 549755813888)⟩
theorem q11EdgeS004G038082E0LogPositive_exact : logPos q11EdgeS004G038082E0LogArgument q11EdgeS004G038082E0LogK = q11EdgeS004G038082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082E0LogArgument q11EdgeS004G038082E0LogK q11EdgeS004G038082E0LogDown q11EdgeS004G038082E0LogUp q11EdgeS004G038082E0LogY q11EdgeS004G038082E0LogH0 q11EdgeS004G038082E0LogP6 q11EdgeS004G038082E0LogPositive
    q11EdgeS004G038082E0LogDown_exact q11EdgeS004G038082E0LogUp_exact q11EdgeS004G038082E0LogY_exact q11EdgeS004G038082E0LogH0_exact q11EdgeS004G038082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E0LogDown = N3.frac (32991158819) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G038082E0LogUp = N3.frac (1055717082209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082E0LogY = N3.frac (-1368579549) (67350897187) := rfl
  have hBridge7 : q11EdgeS004G038082E0LogH0 = N3.frac (105646795495539448045752328260064420505190142821351525296520576609108267399176481833614156518185721225065031604) (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695) := rfl
  have hBridge8 : q11EdgeS004G038082E0LogP6 = N3.frac (43175815711822314053013202005195885624633519760442006727395727102468735580144141657868165410093070175979660401) (8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (32991158819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32991158818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (67350897187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67350897186 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1368579549 : Int) * 1 < (0 : Int) * 67350897187 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1368579548 rfl
  have hBridge16 : q11EdgeS004G038082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082E0LogY) = N3.frac (1368579549) (67350897187) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1368579549) (67350897187))
  have hInt18 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1368579549 : Int) * (105646795495539448045752328260064420505190142821351525296520576609108267399176481833614156518185721225065031604 : Int) * (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 : Int) = (-144586043732580609318164652775858919325939477821690858060774222004913341889336352479254355367674024652439228448273066596 : Int) * 67350897187 * 105632253090979720960664495212035841447228598683541273725477889867545021280710144517817970746199224009800471695 := rfl
  have hBridge22 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0) = N3.frac (-144586043732580609318164652775858919325939477821690858060774222004913341889336352479254355367674024652439228448273066596) (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-144586043732580609318164652775858919325939477821690858060774222004913341889336352479254355367674024652439228448273066596 : Int) * (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 : Int) = (-289172087465161218636329305551717838651878955643381716121548444009826683778672704958508710735348049304878456896546133192 : Int) * 1 * 7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) = N3.frac (-289172087465161218636329305551717838651878955643381716121548444009826683778672704958508710735348049304878456896546133192) (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (586764742149938732078434835942565150794910619704869804604007331595459391989598390733103407856087002973908754285684950812496387726158018559347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1368579549 : Int) * (43175815711822314053013202005195885624633519760442006727395727102468735580144141657868165410093070175979660401 : Int) * (586764742149938732078434835942565150794910619704869804604007331595459391989598390733103407856087002973908754285684950812496387726158018559347 : Int) = (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149 : Int) * 67350897187 * 8712055320076648529626881745945243525162702443286604597254469705264260357292371383256112523448558689411787334705886979092431725681 := rfl
  have hBridge32 : ((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) = N3.frac (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149) (586764742149938732078434835942565150794910619704869804604007331595459391989598390733103407856087002973908754285684950812496387726158018559347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (67350897187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1368579549 : Int) * (-1368579549 : Int) * (4536143351893844512969 : Int) = (1873009981941043401 : Int) * 67350897187 * 67350897187 := rfl
  have hBridge37 : (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) = N3.frac (1873009981941043401) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082E0LogY ^ 2) = (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogY) := pow_two q11EdgeS004G038082E0LogY
  have hBridge39 : (q11EdgeS004G038082E0LogY ^ 2) = N3.frac (1873009981941043401) (4536143351893844512969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4536143351893844512969 - (1873009981941043401 : Int) * 1) * (4536143351893844512969 : Int) = (4534270341911903469568 : Int) * 1 * 4536143351893844512969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2)) = N3.frac (4534270341911903469568) (4536143351893844512969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (586764742149938732078434835942565150794910619704869804604007331595459391989598390733103407856087002973908754285684950812496387726158018559347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4536143351893844512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (586522462280489928761647548367318141079655547756842107494662816354402686846561012579722857502446282533056681325539400835529925490791503888384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4534270341911903469568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149 : Int) * 4536143351893844512969 * (586522462280489928761647548367318141079655547756842107494662816354402686846561012579722857502446282533056681325539400835529925490791503888384 : Int) = (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149 : Int) * 586764742149938732078434835942565150794910619704869804604007331595459391989598390733103407856087002973908754285684950812496387726158018559347 * (4534270341911903469568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))) = N3.frac (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149) (586522462280489928761647548367318141079655547756842107494662816354402686846561012579722857502446282533056681325539400835529925490791503888384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (586522462280489928761647548367318141079655547756842107494662816354402686846561012579722857502446282533056681325539400835529925490791503888384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149 : Int) * (293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192 : Int) = (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149 : Int) * 1 * 586522462280489928761647548367318141079655547756842107494662816354402686846561012579722857502446282533056681325539400835529925490791503888384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2)))) = N3.frac (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149) (293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G038082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G038082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G038082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1055717082209 : Int) * 34359738368 - (32991158819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS004G038082E0LogUp - q11EdgeS004G038082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1055717082208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (32991158819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (1055717082208 : Int) = (1 : Int) * 1099511627776 * (32991158819 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082E0LogUp - q11EdgeS004G038082E0LogDown) / q11EdgeS004G038082E0LogDown) = N3.frac (1) (1055717082208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-289172087465161218636329305551717838651878955643381716121548444009826683778672704958508710735348049304878456896546133192 : Int) * 293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192 - (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149 : Int) * 7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965) * (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) = (-655592209951017707157162981047316885681537341367545790306856319565176712683006978389697759106478391289996667185029857843230525167342079003723 : Int) * 7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 * 293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) = N3.frac (-655592209951017707157162981047316885681537341367545790306856319565176712683006978389697759106478391289996667185029857843230525167342079003723) (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-655592209951017707157162981047316885681537341367545790306856319565176712683006978389697759106478391289996667185029857843230525167342079003723 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560) * (1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 : Int) = (2069898538457193170042915004622069262639791316731538975268829541264555258432789475034277675026050013085102384087965673585736657991236599438914344047305733029 : Int) * 16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) + ((q11EdgeS004G038082E0LogK : Rat) * L2.lo)) = N3.frac (2069898538457193170042915004622069262639791316731538975268829541264555258432789475034277675026050013085102384087965673585736657991236599438914344047305733029) (1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-289172087465161218636329305551717838651878955643381716121548444009826683778672704958508710735348049304878456896546133192 : Int) * 293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192 + (59089538394592896534809170091316880804816525764028309607634210142423738926873922745117326118402574029467594264773739149 : Int) * 7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965) * (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) = (-655592209951017707150663131823911667062708332657500933418326501731133598626167215274031147824522259788033761312005574699989089798216967697333 : Int) * 7114427017561738143523663288227079722271326636021271875755685822910733776370836009767469837308237607303253449514048621965 * 293261231140244964380823774183659070539827773878421053747331408177201343423280506289861428751223141266528340662769700417764962745395751944192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) = N3.frac (-655592209951017707150663131823911667062708332657500933418326501731133598626167215274031147824522259788033761312005574699989089798216967697333) (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1055717082208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-655592209951017707150663131823911667062708332657500933418326501731133598626167215274031147824522259788033761312005574699989089798216967697333 : Int) * 1055717082208 + (1 : Int) * 16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560) * (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) = (-655592209935739591465559890330236723050182768043130878048203972597785975678440990725593488709457050030081100714623192539958076836270196569013 : Int) * 16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 * 1055717082208 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) + ((q11EdgeS004G038082E0LogUp - q11EdgeS004G038082E0LogDown) / q11EdgeS004G038082E0LogDown)) = N3.frac (-655592209935739591465559890330236723050182768043130878048203972597785975678440990725593488709457050030081100714623192539958076836270196569013) (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-655592209935739591465559890330236723050182768043130878048203972597785975678440990725593488709457050030081100714623192539958076836270196569013 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560) * (1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 : Int) = (2069898538458650204699807955265847787869554842549850419553081078787254333456132794217970265565370214668182706700064482908340891332832873765302144826838502491 : Int) * 16129367712713473040945307580101248879690527563313157956103227449746073888280427845942378581317272769659058736452333522977072950996766356930560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) + ((q11EdgeS004G038082E0LogUp - q11EdgeS004G038082E0LogDown) / q11EdgeS004G038082E0LogDown)) + ((q11EdgeS004G038082E0LogK : Rat) * L2.hi)) = N3.frac (2069898538458650204699807955265847787869554842549850419553081078787254333456132794217970265565370214668182706700064482908340891332832873765302144826838502491) (1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1479556161064 : Int) * 1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 ≤ (2069898538457193170042915004622069262639791316731538975268829541264555258432789475034277675026050013085102384087965673585736657991236599438914344047305733029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365255364230113488683185356209940179561613458706289823261545414232973703128256322444399425578235910823206459962652683327240319723159917688422469852677013504 rfl
  have hInt115 : (2069898538457193170042915004622069262639791316731538975268829541264555258432789475034277675026050013085102384087965673585736657991236599438914344047305733029 : Int) * 1099511627776 < ((1479556161064 : Int)+1) * 1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1172961008518592665276595106064730314488462793593320119756721974086621050926807673483638082558253267801810585673746921754038762670177938311577530147322986495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) + ((q11EdgeS004G038082E0LogK : Rat) * L2.lo))) = N3.frac (1479556161064) 1099511627776 := root129_rdn_cert (1479556161064 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1479556161066 : Int)-1) * 1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 < (2069898538458650204699807955265847787869554842549850419553081078787254333456132794217970265565370214668182706700064482908340891332832873765302144826838502491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429065538807821155643958296545248361556155739113619143656880553839137022429760104794574492534844347582171484374277591093012672153510807021299525749640790015 rfl
  have hInt119 : (2069898538458650204699807955265847787869554842549850419553081078787254333456132794217970265565370214668182706700064482908340891332832873765302144826838502491 : Int) * 1099511627776 ≤ (1479556161066 : Int) * 1538216372748706153959780462274670494050076252299609943018267388319594754055063995928037508136489178625017045636399605081279082393337856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1109150833940884998315822165729422132493920513185990799361386834480457731625303891133463015601644831042845561262122013988266410239827048978700474250359209984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) + ((q11EdgeS004G038082E0LogUp - q11EdgeS004G038082E0LogDown) / q11EdgeS004G038082E0LogDown)) + ((q11EdgeS004G038082E0LogK : Rat) * L2.hi))) = N3.frac (1479556161066) 1099511627776 := root129_rup_cert (1479556161066 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082E0LogPositive.lo = N3.frac (184944520133) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G038082E0LogPositive.hi = N3.frac (739778080533) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1479556161064 : Int) * 137438953472 = (184944520133 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) + ((q11EdgeS004G038082E0LogK : Rat) * L2.lo))) = q11EdgeS004G038082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1479556161066 : Int) * 549755813888 = (739778080533 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082E0LogY * q11EdgeS004G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082E0LogY) * q11EdgeS004G038082E0LogP6) / ((1 : Rat) - (q11EdgeS004G038082E0LogY ^ 2))))) + ((q11EdgeS004G038082E0LogUp - q11EdgeS004G038082E0LogDown) / q11EdgeS004G038082E0LogDown)) + ((q11EdgeS004G038082E0LogK : Rat) * L2.hi))) = q11EdgeS004G038082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082E0LogValue : QI := ⟨((184944520133 : Rat) / 137438953472), ((739778080533 : Rat) / 549755813888)⟩
theorem q11EdgeS004G038082E0LogValue_exact : logI q11EdgeS004G038082E0LogArgument = q11EdgeS004G038082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082E0LogArgument q11EdgeS004G038082E0LogK q11EdgeS004G038082E0LogPositive q11EdgeS004G038082E0LogValue q11EdgeS004G038082E0LogK_exact q11EdgeS004G038082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E0LogArgument = N3.frac (306293466393988980365059836586049435857361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (306293466393988980365059836586049435857361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306293466393988980365059836586049435857360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082E0LogPositive.lo = N3.frac (184944520133) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G038082E0LogPositive.hi = N3.frac (739778080533) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G038082E0LogValue.lo = N3.frac (184944520133) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G038082E0LogValue.hi = N3.frac (739778080533) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (184944520133 : Int) * 137438953472 = (184944520133 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G038082E0LogPositive.lo = q11EdgeS004G038082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (739778080533 : Int) * 549755813888 = (739778080533 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G038082E0LogPositive.hi = q11EdgeS004G038082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082E0AtanMagnitude : Rat := ((468903489011562273481 : Rat) / 293977863770000000000)
def q11EdgeS004G038082E0AtanReduced : Rat := ((293977863770000000000 : Rat) / 468903489011562273481)
def q11EdgeS004G038082E0AtanRatio : Rat := ((-230799011954686820443 : Rat) / 2757547547356249093924)
def q11EdgeS004G038082E0AtanDown : Rat := ((-46013022979 : Rat) / 549755813888)
def q11EdgeS004G038082E0AtanUp : Rat := ((-92026045957 : Rat) / 1099511627776)
def q11EdgeS004G038082E0AtanIndex : Nat := 3
theorem q11EdgeS004G038082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082E0AtanArgument = q11EdgeS004G038082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082E0AtanArgument = N3.frac (468903489011562273481) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (468903489011562273481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468903489011562273481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082E0AtanMagnitude = N3.frac (468903489011562273481) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (468903489011562273481 : Int) * 293977863770000000000 = (468903489011562273481 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082E0AtanArgument = q11EdgeS004G038082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082E0AtanMagnitude = q11EdgeS004G038082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G038082E0AtanMagnitude = N3.frac (468903489011562273481) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (1 : Int) * 293977863770000000000 < (468903489011562273481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174925625241562273480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293977863770000000000 * (468903489011562273481 : Int) = (293977863770000000000 : Int) * 1 * (468903489011562273481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082E0AtanMagnitude) = N3.frac (293977863770000000000) (468903489011562273481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082E0AtanReduced = N3.frac (293977863770000000000) (468903489011562273481) := rfl
  have hInt14 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293977863770000000000 : Int) * 468903489011562273481 = (293977863770000000000 : Int) * 468903489011562273481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082E0AtanMagnitude) = q11EdgeS004G038082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082E0AtanIndex_exact : atIdx q11EdgeS004G038082E0AtanReduced = q11EdgeS004G038082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G038082E0AtanReduced = N3.frac (293977863770000000000) (468903489011562273481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (468903489011562273481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468903489011562273480 rfl
  have hInt12 : (1 : Int) * 468903489011562273481 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1882919421148437726519 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (468903489011562273481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468903489011562273480 rfl
  have hInt24 : (3 : Int) * 468903489011562273481 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945112443125313179557 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (468903489011562273481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468903489011562273480 rfl
  have hInt36 : (5 : Int) * 468903489011562273481 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7305465102188632595 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G038082E0AtanIndex]
theorem q11EdgeS004G038082E0AtanRatio_exact : (q11EdgeS004G038082E0AtanReduced - (q11EdgeS004G038082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082E0AtanReduced * ((q11EdgeS004G038082E0AtanIndex : Rat) / 4)) = q11EdgeS004G038082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G038082E0AtanReduced = N3.frac (293977863770000000000) (468903489011562273481) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G038082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1875613956046249093924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293977863770000000000 : Int) * 4 - (3 : Int) * 468903489011562273481) * (1875613956046249093924 : Int) = (-230799011954686820443 : Int) * 468903489011562273481 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082E0AtanReduced - ((q11EdgeS004G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-230799011954686820443) (1875613956046249093924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293977863770000000000 : Int) * (3 : Int) * (468903489011562273481 : Int) = (220483397827500000000 : Int) * 468903489011562273481 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082E0AtanReduced * ((q11EdgeS004G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (220483397827500000000) (468903489011562273481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 468903489011562273481 + (220483397827500000000 : Int) * 1) * (468903489011562273481 : Int) = (689386886839062273481 : Int) * 1 * 468903489011562273481 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082E0AtanReduced * ((q11EdgeS004G038082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (689386886839062273481) (468903489011562273481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1875613956046249093924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (468903489011562273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2757547547356249093924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (689386886839062273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-230799011954686820443 : Int) * 468903489011562273481 * (2757547547356249093924 : Int) = (-230799011954686820443 : Int) * 1875613956046249093924 * (689386886839062273481 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082E0AtanReduced - ((q11EdgeS004G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082E0AtanReduced * ((q11EdgeS004G038082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-230799011954686820443) (2757547547356249093924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082E0AtanRatio = N3.frac (-230799011954686820443) (2757547547356249093924) := rfl
  have hInt35 : (2757547547356249093924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2757547547356249093924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-230799011954686820443 : Int) * 2757547547356249093924 = (-230799011954686820443 : Int) * 2757547547356249093924 := rfl
  have hBridge38 : ((q11EdgeS004G038082E0AtanReduced - ((q11EdgeS004G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082E0AtanReduced * ((q11EdgeS004G038082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082E0AtanDown_exact : rdn q11EdgeS004G038082E0AtanRatio = q11EdgeS004G038082E0AtanDown := by
  have hBridge1 : q11EdgeS004G038082E0AtanRatio = N3.frac (-230799011954686820443) (2757547547356249093924) := rfl
  have hInt2 : 0 < (2757547547356249093924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-92026045958 : Int) * 2757547547356249093924 ≤ (-230799011954686820443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 986171018369119134424 rfl
  have hInt4 : (-230799011954686820443 : Int) * 1099511627776 < ((-92026045958 : Int)+1) * 2757547547356249093924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1771376528987129959499 rfl
  have hBridge5 : (rdn q11EdgeS004G038082E0AtanRatio) = N3.frac (-92026045958) 1099511627776 := root129_rdn_cert (-92026045958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92026045958 : Int) * 549755813888 = (-46013022979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082E0AtanRatio) = q11EdgeS004G038082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082E0AtanUp_exact : rup q11EdgeS004G038082E0AtanRatio = q11EdgeS004G038082E0AtanUp := by
  have hBridge1 : q11EdgeS004G038082E0AtanRatio = N3.frac (-230799011954686820443) (2757547547356249093924) := rfl
  have hInt2 : 0 < (2757547547356249093924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-92026045957 : Int)-1) * 2757547547356249093924 < (-230799011954686820443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 986171018369119134423 rfl
  have hInt4 : (-230799011954686820443 : Int) * 1099511627776 ≤ (-92026045957 : Int) * 2757547547356249093924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1771376528987129959500 rfl
  have hBridge5 : (rup q11EdgeS004G038082E0AtanRatio) = N3.frac (-92026045957) 1099511627776 := root129_rup_cert (-92026045957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082E0AtanUp = N3.frac (-92026045957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92026045957 : Int) * 1099511627776 = (-92026045957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082E0AtanRatio) = q11EdgeS004G038082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082E0AtanH0 : Rat := ((113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041 : Rat) / (45 * 2 ^ 390))
def q11EdgeS004G038082E0AtanH1 : Rat := ((124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279 : Rat) / (45 * 2 ^ 312))
def q11EdgeS004G038082E0AtanH2 : Rat := ((247226362446857326445013467585263733422017901751701431901852799968343921 : Rat) / (45 * 2 ^ 234))
def q11EdgeS004G038082E0AtanH3 : Rat := ((817641156239131308145885469953085887614094682669 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G038082E0AtanH4 : Rat := ((300499201762476035648365 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G038082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082E0AtanP1 : Rat := ((2117198283665982034441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G038082E0AtanP2 : Rat := ((4482528572358180129098196199804173310182481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G038082E0AtanP3 : Rat := ((9490401799880463728390431411947677396361733456797605037336828121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G038082E0AtanP4 : Rat := ((20093062402007464509338919123448855831501558868309281242681127973989286799597519315361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G038082E0AtanP5 : Rat := ((42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G038082E0AtanP6 : Rat := ((90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G038082E0AtanH6_exact : hsum (-q11EdgeS004G038082E0AtanDown ^ 2) 6 0 = q11EdgeS004G038082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge8 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (-2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082E0AtanH5_exact : hsum (-q11EdgeS004G038082E0AtanDown ^ 2) 5 1 = q11EdgeS004G038082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge8 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (-2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2117198283665982034441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH6)) = q11EdgeS004G038082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E0AtanDown ^ 2) 5 0 q11EdgeS004G038082E0AtanH6 q11EdgeS004G038082E0AtanH5 q11EdgeS004G038082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db1fe1ffbe8de773 : q11EdgeS004G038082E0AtanH4 = N3.frac (300499201762476035648365) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanH4_exact : hsum (-q11EdgeS004G038082E0AtanDown ^ 2) 4 2 = q11EdgeS004G038082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge8 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (-2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E0AtanH4 = N3.frac (300499201762476035648365) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db1fe1ffbe8de773
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2117198283665982034441 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-192472571242362003131 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH5) = N3.frac (-192472571242362003131) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-192472571242362003131 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300499201762476035648365 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH5)) = N3.frac (300499201762476035648365) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300499201762476035648365 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300499201762476035648365 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH5)) = q11EdgeS004G038082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E0AtanDown ^ 2) 4 1 q11EdgeS004G038082E0AtanH5 q11EdgeS004G038082E0AtanH4 q11EdgeS004G038082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a708cab6c8a5bc37 : q11EdgeS004G038082E0AtanH3 = N3.frac (817641156239131308145885469953085887614094682669) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanH3_exact : hsum (-q11EdgeS004G038082E0AtanDown ^ 2) 3 3 = q11EdgeS004G038082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge8 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (-2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E0AtanH3 = N3.frac (817641156239131308145885469953085887614094682669) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a708cab6c8a5bc37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E0AtanH4 = N3.frac (300499201762476035648365) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db1fe1ffbe8de773
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2117198283665982034441 : Int) * (300499201762476035648365 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-636216394214511906241035492831901563195338965 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH4) = N3.frac (-636216394214511906241035492831901563195338965) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-636216394214511906241035492831901563195338965 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (817641156239131308145885469953085887614094682669 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH4)) = N3.frac (817641156239131308145885469953085887614094682669) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (817641156239131308145885469953085887614094682669 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (817641156239131308145885469953085887614094682669 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH4)) = q11EdgeS004G038082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E0AtanDown ^ 2) 3 2 q11EdgeS004G038082E0AtanH4 q11EdgeS004G038082E0AtanH3 q11EdgeS004G038082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b20cc324d2283aa7 : q11EdgeS004G038082E0AtanH2 = N3.frac (247226362446857326445013467585263733422017901751701431901852799968343921) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanH2_exact : hsum (-q11EdgeS004G038082E0AtanDown ^ 2) 2 4 = q11EdgeS004G038082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge8 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (-2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E0AtanH2 = N3.frac (247226362446857326445013467585263733422017901751701431901852799968343921) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b20cc324d2283aa7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E0AtanH3 = N3.frac (817641156239131308145885469953085887614094682669) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a708cab6c8a5bc37
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2117198283665982034441 : Int) * (817641156239131308145885469953085887614094682669 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-247301207520593980527548691341836573244404249286496816799614417686147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH3) = N3.frac (-247301207520593980527548691341836573244404249286496816799614417686147) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-247301207520593980527548691341836573244404249286496816799614417686147 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (247226362446857326445013467585263733422017901751701431901852799968343921 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH3)) = N3.frac (247226362446857326445013467585263733422017901751701431901852799968343921) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (247226362446857326445013467585263733422017901751701431901852799968343921 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (247226362446857326445013467585263733422017901751701431901852799968343921 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH3)) = q11EdgeS004G038082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E0AtanDown ^ 2) 2 3 q11EdgeS004G038082E0AtanH3 q11EdgeS004G038082E0AtanH2 q11EdgeS004G038082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ccef90e7cad3d58 : q11EdgeS004G038082E0AtanH1 = N3.frac (124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279) (((45 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanH1_exact : hsum (-q11EdgeS004G038082E0AtanDown ^ 2) 1 5 = q11EdgeS004G038082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge8 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (-2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E0AtanH1 = N3.frac (124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ccef90e7cad3d58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E0AtanH2 = N3.frac (247226362446857326445013467585263733422017901751701431901852799968343921) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b20cc324d2283aa7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-2117198283665982034441 : Int) * (247226362446857326445013467585263733422017901751701431901852799968343921 : Int) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (-523427230249470326125159092496112671765343964799895532983364349862928951454917547905154983161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH2) = N3.frac (-523427230249470326125159092496112671765343964799895532983364349862928951454917547905154983161) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 312 : Nat) : Int) + (-523427230249470326125159092496112671765343964799895532983364349862928951454917547905154983161 : Int) * 3) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279 : Int) * 3 * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH2)) = N3.frac (124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279 : Int) * ((45 * 2 ^ 312 : Nat) : Int) = (124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279 : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH2)) = q11EdgeS004G038082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E0AtanDown ^ 2) 1 4 q11EdgeS004G038082E0AtanH2 q11EdgeS004G038082E0AtanH1 q11EdgeS004G038082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bd63450f449bd7c9 : q11EdgeS004G038082E0AtanH0 = N3.frac (113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041) (((45 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanH0_exact : hsum (-q11EdgeS004G038082E0AtanDown ^ 2) 0 6 = q11EdgeS004G038082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge8 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (-2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E0AtanH0 = N3.frac (113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd63450f449bd7c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E0AtanH1 = N3.frac (124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ccef90e7cad3d58
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-2117198283665982034441 : Int) * (124632063155741354814208144003376081543236874142035227706101104858470258106004489680002779798279 : Int) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (-263870790203085872981775092597328555362408197354407686570353375174756091910281429405320346299111625519550184010527039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH1) = N3.frac (-263870790203085872981775092597328555362408197354407686570353375174756091910281429405320346299111625519550184010527039) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 390 : Nat) : Int) + (-263870790203085872981775092597328555362408197354407686570353375174756091910281429405320346299111625519550184010527039 : Int) * 1) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041 : Int) * 1 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH1)) = N3.frac (113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041 : Int) * ((45 * 2 ^ 390 : Nat) : Int) = (113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041 : Int) * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082E0AtanDown ^ 2)) * q11EdgeS004G038082E0AtanH1)) = q11EdgeS004G038082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E0AtanDown ^ 2) 0 5 q11EdgeS004G038082E0AtanH1 q11EdgeS004G038082E0AtanH0 q11EdgeS004G038082E0AtanH1_exact hBridge33
theorem q11EdgeS004G038082E0AtanP0_exact : (q11EdgeS004G038082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_65fc5c3f02d5d2b5 : q11EdgeS004G038082E0AtanP1 = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanP1_exact : (q11EdgeS004G038082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G038082E0AtanP1 = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65fc5c3f02d5d2b5
  have hBridge2 : q11EdgeS004G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge10 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2117198283665982034441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E0AtanP0 * (q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2117198283665982034441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2117198283665982034441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E0AtanP0 * (q11EdgeS004G038082E0AtanDown ^ 2)) = q11EdgeS004G038082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0AtanDown ^ 2) 0 q11EdgeS004G038082E0AtanP0 q11EdgeS004G038082E0AtanP1 q11EdgeS004G038082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a494ae08042317dd : q11EdgeS004G038082E0AtanP2 = N3.frac (4482528572358180129098196199804173310182481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanP2_exact : (q11EdgeS004G038082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G038082E0AtanP2 = N3.frac (4482528572358180129098196199804173310182481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a494ae08042317dd
  have hBridge2 : q11EdgeS004G038082E0AtanP1 = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65fc5c3f02d5d2b5
  have hBridge3 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge10 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2117198283665982034441 : Int) * (2117198283665982034441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4482528572358180129098196199804173310182481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E0AtanP1 * (q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (4482528572358180129098196199804173310182481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4482528572358180129098196199804173310182481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4482528572358180129098196199804173310182481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E0AtanP1 * (q11EdgeS004G038082E0AtanDown ^ 2)) = q11EdgeS004G038082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0AtanDown ^ 2) 1 q11EdgeS004G038082E0AtanP1 q11EdgeS004G038082E0AtanP2 q11EdgeS004G038082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3bdb3c711ccabdd2 : q11EdgeS004G038082E0AtanP3 = N3.frac (9490401799880463728390431411947677396361733456797605037336828121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanP3_exact : (q11EdgeS004G038082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G038082E0AtanP3 = N3.frac (9490401799880463728390431411947677396361733456797605037336828121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3bdb3c711ccabdd2
  have hBridge2 : q11EdgeS004G038082E0AtanP2 = N3.frac (4482528572358180129098196199804173310182481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a494ae08042317dd
  have hBridge3 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge10 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4482528572358180129098196199804173310182481 : Int) * (2117198283665982034441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9490401799880463728390431411947677396361733456797605037336828121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E0AtanP2 * (q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (9490401799880463728390431411947677396361733456797605037336828121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9490401799880463728390431411947677396361733456797605037336828121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9490401799880463728390431411947677396361733456797605037336828121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E0AtanP2 * (q11EdgeS004G038082E0AtanDown ^ 2)) = q11EdgeS004G038082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0AtanDown ^ 2) 2 q11EdgeS004G038082E0AtanP2 q11EdgeS004G038082E0AtanP3 q11EdgeS004G038082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7628a2c6cd9074fb : q11EdgeS004G038082E0AtanP4 = N3.frac (20093062402007464509338919123448855831501558868309281242681127973989286799597519315361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanP4_exact : (q11EdgeS004G038082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G038082E0AtanP4 = N3.frac (20093062402007464509338919123448855831501558868309281242681127973989286799597519315361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7628a2c6cd9074fb
  have hBridge2 : q11EdgeS004G038082E0AtanP3 = N3.frac (9490401799880463728390431411947677396361733456797605037336828121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3bdb3c711ccabdd2
  have hBridge3 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge10 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9490401799880463728390431411947677396361733456797605037336828121 : Int) * (2117198283665982034441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (20093062402007464509338919123448855831501558868309281242681127973989286799597519315361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E0AtanP3 * (q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (20093062402007464509338919123448855831501558868309281242681127973989286799597519315361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20093062402007464509338919123448855831501558868309281242681127973989286799597519315361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (20093062402007464509338919123448855831501558868309281242681127973989286799597519315361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E0AtanP3 * (q11EdgeS004G038082E0AtanDown ^ 2)) = q11EdgeS004G038082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0AtanDown ^ 2) 3 q11EdgeS004G038082E0AtanP3 q11EdgeS004G038082E0AtanP4 q11EdgeS004G038082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9f0e67b06331a2be : q11EdgeS004G038082E0AtanP5 = N3.frac (42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanP5_exact : (q11EdgeS004G038082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G038082E0AtanP5 = N3.frac (42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9f0e67b06331a2be
  have hBridge2 : q11EdgeS004G038082E0AtanP4 = N3.frac (20093062402007464509338919123448855831501558868309281242681127973989286799597519315361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7628a2c6cd9074fb
  have hBridge3 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge10 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20093062402007464509338919123448855831501558868309281242681127973989286799597519315361 : Int) * (2117198283665982034441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E0AtanP4 * (q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E0AtanP4 * (q11EdgeS004G038082E0AtanDown ^ 2)) = q11EdgeS004G038082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0AtanDown ^ 2) 4 q11EdgeS004G038082E0AtanP4 q11EdgeS004G038082E0AtanP5 q11EdgeS004G038082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0921a47c9772659 : q11EdgeS004G038082E0AtanP6 = N3.frac (90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanP6_exact : (q11EdgeS004G038082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G038082E0AtanP6 = N3.frac (90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0921a47c9772659
  have hBridge2 : q11EdgeS004G038082E0AtanP5 = N3.frac (42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9f0e67b06331a2be
  have hBridge3 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46013022979 : Int) * (-46013022979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2117198283665982034441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E0AtanDown ^ 2) = (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanDown) := pow_two q11EdgeS004G038082E0AtanDown
  have hBridge10 : (q11EdgeS004G038082E0AtanDown ^ 2) = N3.frac (2117198283665982034441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42540997231123678188994694449639419806584067182884948230948131187036604922056494739076226498783912242348201 : Int) * (2117198283665982034441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E0AtanP5 * (q11EdgeS004G038082E0AtanDown ^ 2)) = N3.frac (90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E0AtanP5 * (q11EdgeS004G038082E0AtanDown ^ 2)) = q11EdgeS004G038082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E0AtanDown ^ 2) 5 q11EdgeS004G038082E0AtanP5 q11EdgeS004G038082E0AtanP6 q11EdgeS004G038082E0AtanP5_exact hBridge19
def q11EdgeS004G038082E0AtanSeries : QI := ⟨((-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263 : Rat) / (585 * 2 ^ 507)), ((-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873 : Rat) / (585 * 2 ^ 507))⟩
def q11EdgeS004G038082E0AtanShifted : QI := ⟨((13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801 : Rat) / (55789947509765625 * 2 ^ 507)), ((13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS004G038082E0AtanPositive : QI := ⟨((23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801 : Rat) / (55789947509765625 * 2 ^ 507)), ((23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS004G038082E0AtanValue : QI := ⟨((1111383931625 : Rat) / 1099511627776), ((1111383931627 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_65c82d6d5039f343 : q11EdgeS004G038082E0AtanSeries.lo = N3.frac (-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c1dc580f02a53ab : q11EdgeS004G038082E0AtanSeries.hi = N3.frac (-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanSeries_exact : atser q11EdgeS004G038082E0AtanRatio = q11EdgeS004G038082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082E0AtanRatio q11EdgeS004G038082E0AtanDown q11EdgeS004G038082E0AtanUp q11EdgeS004G038082E0AtanH0 q11EdgeS004G038082E0AtanP6 q11EdgeS004G038082E0AtanSeries
    q11EdgeS004G038082E0AtanDown_exact q11EdgeS004G038082E0AtanUp_exact q11EdgeS004G038082E0AtanH0_exact q11EdgeS004G038082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E0AtanDown = N3.frac (-46013022979) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082E0AtanUp = N3.frac (-92026045957) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082E0AtanH0 = N3.frac (113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd63450f449bd7c9
  have hBridge7 : q11EdgeS004G038082E0AtanP6 = N3.frac (90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0921a47c9772659
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-46013022979 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46013022978 rfl
  have hBridge11 : q11EdgeS004G038082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (-46013022979 : Int) * (113213907055413014258381860395816279203267240901586078717120731629052922610001685131467766467769445420003538428073103041 : Int) * (((45 * 2 ^ 429 : Nat) : Int) : Int) = (-5209314106883089251406579185749464490442215367482608917557379065164904232061116193182948974479281154984709119952237228917367779139 : Int) * 549755813888 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanH0) = N3.frac (-5209314106883089251406579185749464490442215367482608917557379065164904232061116193182948974479281154984709119952237228917367779139) (((45 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G038082E0AtanDown) = N3.frac (46013022979) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46013022979) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (46013022979 : Int) * (90067726323174345505516811669679874689742010756420387170261212249736452125416957922499458349211599372159715332939144137096390641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4144288360974504339968630426627795431672939636516836446649305944679519658340743874844243678137326728444526954472627474788809348902293539539 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G038082E0AtanDown) * q11EdgeS004G038082E0AtanP6) = N3.frac (4144288360974504339968630426627795431672939636516836446649305944679519658340743874844243678137326728444526954472627474788809348902293539539) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4144288360974504339968630426627795431672939636516836446649305944679519658340743874844243678137326728444526954472627474788809348902293539539 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4144288360974504339968630426627795431672939636516836446649305944679519658340743874844243678137326728444526954472627474788809348902293539539 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G038082E0AtanDown) * q11EdgeS004G038082E0AtanP6) / (13 : Rat)) = N3.frac (4144288360974504339968630426627795431672939636516836446649305944679519658340743874844243678137326728444526954472627474788809348902293539539) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt33 : ((-5209314106883089251406579185749464490442215367482608917557379065164904232061116193182948974479281154984709119952237228917367779139 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4144288360974504339968630426627795431672939636516836446649305944679519658340743874844243678137326728444526954472627474788809348902293539539 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanH0) - (((-q11EdgeS004G038082E0AtanDown) * q11EdgeS004G038082E0AtanP6) / (13 : Rat))) = N3.frac (-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt38 : ((-5209314106883089251406579185749464490442215367482608917557379065164904232061116193182948974479281154984709119952237228917367779139 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4144288360974504339968630426627795431672939636516836446649305944679519658340743874844243678137326728444526954472627474788809348902293539539 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-20467441560454301589641920735379779746856693406238137894596828968925549181360545202437254401920917213396145839633730246322736953950066932134249004249323753 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanH0) + (((-q11EdgeS004G038082E0AtanDown) * q11EdgeS004G038082E0AtanP6) / (13 : Rat))) = N3.frac (-20467441560454301589641920735379779746856693406238137894596828968925549181360545202437254401920917213396145839633730246322736953950066932134249004249323753) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-92026045957 : Int) * 549755813888 - (-46013022979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G038082E0AtanUp - q11EdgeS004G038082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt48 : ((-20467441560454301589641920735379779746856693406238137894596828968925549181360545202437254401920917213396145839633730246322736953950066932134249004249323753 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 507 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873 : Int) * ((585 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanH0) + (((-q11EdgeS004G038082E0AtanDown) * q11EdgeS004G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G038082E0AtanUp - q11EdgeS004G038082E0AtanDown)) = N3.frac (-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G038082E0AtanSeries.lo = N3.frac (-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65c82d6d5039f343
  have hBridge53 : q11EdgeS004G038082E0AtanSeries.hi = N3.frac (-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c1dc580f02a53ab
  have hInt54 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt56 : (-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanH0) - (((-q11EdgeS004G038082E0AtanDown) * q11EdgeS004G038082E0AtanP6) / (13 : Rat))) = q11EdgeS004G038082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt60 : (-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G038082E0AtanDown * q11EdgeS004G038082E0AtanH0) + (((-q11EdgeS004G038082E0AtanDown) * q11EdgeS004G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G038082E0AtanUp - q11EdgeS004G038082E0AtanDown)) = q11EdgeS004G038082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d20621c2d1ce8504 : q11EdgeS004G038082E0AtanShifted.lo = N3.frac (13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55eb424da06d9811 : q11EdgeS004G038082E0AtanShifted.hi = N3.frac (13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanShifted_exact : atanS q11EdgeS004G038082E0AtanReduced = q11EdgeS004G038082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082E0AtanReduced q11EdgeS004G038082E0AtanRatio q11EdgeS004G038082E0AtanIndex q11EdgeS004G038082E0AtanSeries q11EdgeS004G038082E0AtanShifted
    q11EdgeS004G038082E0AtanIndex_exact q11EdgeS004G038082E0AtanRatio_exact q11EdgeS004G038082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082E0AtanSeries.lo = N3.frac (-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65c82d6d5039f343
  have hBridge9 : q11EdgeS004G038082E0AtanSeries.hi = N3.frac (-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c1dc580f02a53ab
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((643501108793284386802 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (-20467441560454674575594408440770376923595089907826988459164115484205747618895566359206505068869653195327178199039290253748639490422797924975650210667882263 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801 : Int) * 1000000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G038082E0AtanSeries.lo) = N3.frac (13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((643501108793284386803 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (-20467441560231373989308076075301870276711551525273424770395289891380064950234954080951712057222384612042124501361208425679911896040662993441331078601840873 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439 : Int) * 1000000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G038082E0AtanSeries.hi) = N3.frac (13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082E0AtanShifted.lo = N3.frac (13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d20621c2d1ce8504
  have hBridge21 : q11EdgeS004G038082E0AtanShifted.hi = N3.frac (13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55eb424da06d9811
  have hInt22 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G038082E0AtanSeries.lo) = q11EdgeS004G038082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G038082E0AtanSeries.hi) = q11EdgeS004G038082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_81ae627a88970121 : q11EdgeS004G038082E0AtanPositive.lo = N3.frac (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99feb26a36747660 : q11EdgeS004G038082E0AtanPositive.hi = N3.frac (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E0AtanPositive_exact : atanP q11EdgeS004G038082E0AtanMagnitude = q11EdgeS004G038082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082E0AtanMagnitude q11EdgeS004G038082E0AtanReduced q11EdgeS004G038082E0AtanShifted q11EdgeS004G038082E0AtanPositive
    q11EdgeS004G038082E0AtanReduced_exact q11EdgeS004G038082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E0AtanMagnitude = N3.frac (468903489011562273481) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (1 : Int) * 293977863770000000000 < (468903489011562273481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174925625241562273480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082E0AtanShifted.lo = N3.frac (13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d20621c2d1ce8504
  have hBridge24 : q11EdgeS004G038082E0AtanShifted.hi = N3.frac (13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55eb424da06d9811
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (13090331383570389834170392119950073358153485508120891218049805170502350976570094070092220111756899677930097454720216258612529943464244119609150522257189960940277217326439 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082E0AtanShifted.hi) = N3.frac (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (13090331383549094230749043180608740946376930825670404623536216479817709390257120939303623814462087416925200054608879976706765746182444170950065313341842166576126861019801 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082E0AtanShifted.lo) = N3.frac (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082E0AtanPositive.lo = N3.frac (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81ae627a88970121
  have hBridge46 : q11EdgeS004G038082E0AtanPositive.hi = N3.frac (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99feb26a36747660
  have hInt47 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082E0AtanShifted.hi) = q11EdgeS004G038082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082E0AtanShifted.lo) = q11EdgeS004G038082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082E0AtanValue_exact : atanI q11EdgeS004G038082E0AtanArgument = q11EdgeS004G038082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082E0AtanArgument q11EdgeS004G038082E0AtanMagnitude q11EdgeS004G038082E0AtanPositive q11EdgeS004G038082E0AtanValue
    q11EdgeS004G038082E0AtanMagnitude_exact q11EdgeS004G038082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E0AtanArgument = N3.frac (468903489011562273481) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (468903489011562273481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468903489011562273481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082E0AtanPositive.lo = N3.frac (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81ae627a88970121
  have hBridge10 : q11EdgeS004G038082E0AtanPositive.hi = N3.frac (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99feb26a36747660
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (1111383931625 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) ≤ (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11034156451276176536355751367256630019111958004616080317399674852940460867225175803103126288146322494494162847843082030816072734775203628858598734305416850368777028632576 rfl
  have hInt13 : (23628058712659852102804814334026879857098380128819688374786700395067823844263506104624649605451982207924136048345576618838751660792890010944420544825384968264466276059801 : Int) * 1099511627776 < ((1111383931625 : Int)+1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12341496693489973292229648689434599278333544887659223660233692460734322713057229160357725811593105385550621212394010761425041707111307051514902103582583149631222971367423 rfl
  have hBridge14 : (rdn q11EdgeS004G038082E0AtanPositive.lo) = N3.frac (1111383931625) 1099511627776 := root129_rdn_cert (1111383931625 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1111383931627 : Int)-1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) < (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11073267017298565990294850524174134574679432196527377404463823253249922462416596609591849941958920991917527005515384178357336084687623109438874239087079821900385672495103 rfl
  have hInt17 : (23628058712681147706343041539092043018017861811553631115787516600213841950464646071981619820648206493746337708955610040144739778375875423564711325950165316030484136555879 : Int) * 1099511627776 ≤ (1111383931627 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12302386127467583838290549532517094722766070695747926573169544060424861117865808353869002157780506888127257054721708613883778357198887570934626598800920178099614327504896 rfl
  have hBridge18 : (rup q11EdgeS004G038082E0AtanPositive.hi) = N3.frac (1111383931627) 1099511627776 := root129_rup_cert (1111383931627 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082E0AtanValue.lo = N3.frac (1111383931625) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082E0AtanValue.hi = N3.frac (1111383931627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1111383931625 : Int) * 1099511627776 = (1111383931625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082E0AtanPositive.lo) = q11EdgeS004G038082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1111383931627 : Int) * 1099511627776 = (1111383931627 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082E0AtanPositive.hi) = q11EdgeS004G038082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082E0 : EV := ⟨⟨((279819127423 : Rat) / 549755813888), ((559638254851 : Rat) / 1099511627776)⟩, ⟨((184944520133 : Rat) / 274877906944), ((739778080533 : Rat) / 1099511627776)⟩, ⟨((1111383931625 : Rat) / 1099511627776), ((1111383931627 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082E0AtU_exact : edge q11EdgeS004G038082E0U q11EdgeS004G038082Y = q11EdgeS004G038082E0 := by
  refine q11Edge082_exact q11EdgeS004G038082E0U q11EdgeS004G038082Y q11EdgeS004G038082E0LogArgument q11EdgeS004G038082E0AtanArgument q11EdgeS004G038082E0LogValue q11EdgeS004G038082E0AtanValue q11EdgeS004G038082E0
    q11EdgeS004G038082E0LogArgument_exact q11EdgeS004G038082E0AtanArgument_exact q11EdgeS004G038082E0LogValue_exact q11EdgeS004G038082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E0U = N3.frac (468903489011562273481) (282400206314498845000) := rfl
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
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (468903489011562273481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468903489011562273481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082E0LogValue.lo = N3.frac (184944520133) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G038082E0LogValue.hi = N3.frac (739778080533) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (184944520133 : Int) * (274877906944 : Int) = (184944520133 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.lo) = N3.frac (184944520133) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (739778080533 : Int) * (1099511627776 : Int) = (739778080533 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.hi) = N3.frac (739778080533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082E0AtanValue.lo = N3.frac (1111383931625) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082E0AtanValue.hi = N3.frac (1111383931627) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((184944520133 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89933386811 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.lo) - (1 : Rat)) = N3.frac (-89933386811) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (468903489011562273481 : Int) * (-89933386811 : Int) * (77625577632283214713905479680000 : Int) = (-42170078854304317992381340459091 : Int) * 282400206314498845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.lo) - (1 : Rat))) = N3.frac (-42170078854304317992381340459091) (77625577632283214713905479680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (1111383931625 : Int) * (485159860201770091961909248 : Int) = (510503553199095694884765625 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082E0AtanValue.lo) = N3.frac (510503553199095694884765625) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-42170078854304317992381340459091 : Int) * 485159860201770091961909248 + (510503553199095694884765625 : Int) * 77625577632283214713905479680000) * (77625577632283214713905479680000 : Int) = (39510489657550993189181159540909 : Int) * 77625577632283214713905479680000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E0AtanValue.lo)) = N3.frac (39510489657550993189181159540909) (77625577632283214713905479680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((739778080533 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-359733547243 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.hi) - (1 : Rat)) = N3.frac (-359733547243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (468903489011562273481 : Int) * (-359733547243 : Int) * (310502310529132858855621918720000 : Int) = (-168680315416748368480513799562883 : Int) * 282400206314498845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.hi) - (1 : Rat))) = N3.frac (-168680315416748368480513799562883) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (1111383931627 : Int) * (485159860201770091961909248 : Int) = (510503553200014375709046875 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082E0AtanValue.hi) = N3.frac (510503553200014375709046875) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-168680315416748368480513799562883 : Int) * 485159860201770091961909248 + (510503553200014375709046875 : Int) * 310502310529132858855621918720000) * (310502310529132858855621918720000 : Int) = (158041958631260831973276200437117 : Int) * 310502310529132858855621918720000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E0AtanValue.hi)) = N3.frac (158041958631260831973276200437117) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (77625577632283214713905479680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (559638254846 : Int) * 77625577632283214713905479680000 ≤ (39510489657550993189181159540909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57034338253294422264292923408384 rfl
  have hInt80 : (39510489657550993189181159540909 : Int) * 1099511627776 < ((559638254846 : Int)+1) * 77625577632283214713905479680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20591239378988792449612556271615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E0AtanValue.lo))) = N3.frac (559638254846) 1099511627776 := root129_rdn_cert (559638254846 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (310502310529132858855621918720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((559638254851 : Int)-1) * 310502310529132858855621918720000 < (158041958631260831973276200437117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148157108417322570385609606561791 rfl
  have hInt84 : (158041958631260831973276200437117 : Int) * 1099511627776 ≤ (559638254851 : Int) * 310502310529132858855621918720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162345202111810288470012312158208 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E0AtanValue.hi))) = N3.frac (559638254851) 1099511627776 := root129_rup_cert (559638254851 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082E0.g.lo = N3.frac (279819127423) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (559638254846 : Int) * 549755813888 = (279819127423 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E0AtanValue.lo))) = q11EdgeS004G038082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082E0.g.hi = N3.frac (559638254851) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (559638254851 : Int) * 1099511627776 = (559638254851 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E0AtanValue.hi))) = q11EdgeS004G038082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082E0.l.lo = N3.frac (184944520133) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (184944520133 : Int) * 274877906944 = (184944520133 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.lo) = q11EdgeS004G038082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082E0.l.hi = N3.frac (739778080533) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (739778080533 : Int) * 1099511627776 = (739778080533 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E0LogValue.hi) = q11EdgeS004G038082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082E0.a.lo = N3.frac (1111383931625) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1111383931625 : Int) * 1099511627776 = (1111383931625 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082E0AtanValue.lo = q11EdgeS004G038082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082E0.a.hi = N3.frac (1111383931627) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1111383931627 : Int) * 1099511627776 = (1111383931627 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082E0AtanValue.hi = q11EdgeS004G038082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082E0_exact : edge (q11EdgeS004G038082X) q11EdgeS004G038082Y = q11EdgeS004G038082E0 := by
  rw [q11EdgeS004G038082E0U_exact]
  exact q11EdgeS004G038082E0AtU_exact

end Li2Lean.P0.Q11Data
end
