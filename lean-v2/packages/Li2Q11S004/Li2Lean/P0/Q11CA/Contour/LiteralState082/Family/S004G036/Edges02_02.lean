/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G036.Coordinates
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
def q11EdgeS004G036082P02U : Rat := ((7945268593434359 : Rat) / 6529606572111250)
def q11EdgeS004G036082P02LogArgument : Rat := ((107168413605723088897012441740881 : Rat) / 42635761986558428646282376562500)
def q11EdgeS004G036082P02AtanArgument : Rat := ((7945268593434359 : Rat) / 6636348437500000)
theorem q11EdgeS004G036082P02U_exact : q11EdgeS004G036082X - pinnedEdge 2 = q11EdgeS004G036082P02U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (16 : Int) * 3264803286055625) * (6529606572111250 : Int) = (7945268593434359 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 2) = N3.frac (7945268593434359) (6529606572111250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P02U = N3.frac (7945268593434359) (6529606572111250) := rfl
  have hInt9 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7945268593434359 : Int) * 6529606572111250 = (7945268593434359 : Int) * 6529606572111250 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 2) = q11EdgeS004G036082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P02LogArgument_exact : q11EdgeS004G036082P02U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P02LogArgument := by
  have hBridge1 : q11EdgeS004G036082P02U = N3.frac (7945268593434359) (6529606572111250) := rfl
  have hInt2 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7945268593434359 : Int) * (7945268593434359 : Int) * (42635761986558428646282376562500 : Int) = (63127293021814397490762441740881 : Int) * 6529606572111250 * 6529606572111250 := rfl
  have hBridge6 : (q11EdgeS004G036082P02U * q11EdgeS004G036082P02U) = N3.frac (63127293021814397490762441740881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02U ^ 2) = (q11EdgeS004G036082P02U * q11EdgeS004G036082P02U) := pow_two q11EdgeS004G036082P02U
  have hBridge8 : (q11EdgeS004G036082P02U ^ 2) = N3.frac (63127293021814397490762441740881) (42635761986558428646282376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((63127293021814397490762441740881 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 42635761986558428646282376562500) * (42635761986558428646282376562500 : Int) = (107168413605723088897012441740881 : Int) * 42635761986558428646282376562500 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P02U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (107168413605723088897012441740881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P02LogArgument = N3.frac (107168413605723088897012441740881) (42635761986558428646282376562500) := rfl
  have hInt23 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107168413605723088897012441740881 : Int) * 42635761986558428646282376562500 = (107168413605723088897012441740881 : Int) * 42635761986558428646282376562500 := rfl
  have hBridge26 : ((q11EdgeS004G036082P02U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P02AtanArgument_exact : q11EdgeS004G036082P02U / q11EdgeS004G036082Y = q11EdgeS004G036082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P02U = N3.frac (7945268593434359) (6529606572111250) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7945268593434359 : Int) * 5223685257689 * (6636348437500000 : Int) = (7945268593434359 : Int) * 6529606572111250 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P02U / q11EdgeS004G036082Y) = N3.frac (7945268593434359) (6636348437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P02AtanArgument = N3.frac (7945268593434359) (6636348437500000) := rfl
  have hInt10 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7945268593434359 : Int) * 6636348437500000 = (7945268593434359 : Int) * 6636348437500000 := rfl
  have hBridge13 : (q11EdgeS004G036082P02U / q11EdgeS004G036082Y) = q11EdgeS004G036082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P02LogK : Int := 1
def q11EdgeS004G036082P02LogDown : Rat := ((1381855411977 : Rat) / 1099511627776)
def q11EdgeS004G036082P02LogUp : Rat := ((690927705989 : Rat) / 549755813888)
def q11EdgeS004G036082P02LogY : Rat := ((282343784201 : Rat) / 2481367039753)
theorem q11EdgeS004G036082P02LogK_exact : logRed q11EdgeS004G036082P02LogArgument = q11EdgeS004G036082P02LogK := by
  have hBridge1 : q11EdgeS004G036082P02LogArgument = N3.frac (107168413605723088897012441740881) (42635761986558428646282376562500) := rfl
  have hInt2 : (42635761986558428646282376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1555180464721537667525717334021 : Int) * 107168413605723088897012441740881 + (-3909071059345965276821490284501 : Int) * 42635761986558428646282376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P02LogArgument.num = (107168413605723088897012441740881 : Int) ∧ q11EdgeS004G036082P02LogArgument.den = (42635761986558428646282376562500 : Nat) := N3.canonical hInt2 (1555180464721537667525717334021) (-3909071059345965276821490284501) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 106 ≤ 107168413605723088897012441740881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (107168413605723088897012441740881 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 107168413605723088897012441740881 = 106 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 105 ≤ 42635761986558428646282376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42635761986558428646282376562500 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42635761986558428646282376562500 = 105 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85271523973116857292564753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107168413605723088897012441740881 : Int) * 1 * (85271523973116857292564753125000 : Int) = (107168413605723088897012441740881 : Int) * 42635761986558428646282376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P02LogArgument / pow2z (1 : Int)) = N3.frac (107168413605723088897012441740881) (85271523973116857292564753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (85271523973116857292564753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85271523973116857292564753124999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (107168413605723088897012441740881 : Int) * 3 ≤ (4 : Int) * 85271523973116857292564753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19580855075298162479221687277357 rfl
  have hBridge42 : (q11EdgeS004G036082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (85271523973116857292564753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85271523973116857292564753124999 rfl
  have hInt45 : (2 : Int) * 85271523973116857292564753125000 ≤ (107168413605723088897012441740881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150962192870935552105907818972643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G036082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (106 : Int) - 105 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 107168413605723088897012441740881 : Int) - (Nat.log2 42635761986558428646282376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G036082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G036082P02LogDown_exact : rdn (q11EdgeS004G036082P02LogArgument / pow2z q11EdgeS004G036082P02LogK) = q11EdgeS004G036082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogArgument = N3.frac (107168413605723088897012441740881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85271523973116857292564753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107168413605723088897012441740881 : Int) * 1 * (85271523973116857292564753125000 : Int) = (107168413605723088897012441740881 : Int) * 42635761986558428646282376562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P02LogArgument / pow2z q11EdgeS004G036082P02LogK) = N3.frac (107168413605723088897012441740881) (85271523973116857292564753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (85271523973116857292564753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1381855411977 : Int) * 85271523973116857292564753125000 ≤ (107168413605723088897012441740881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22192235880318493344262336185656 rfl
  have hInt18 : (107168413605723088897012441740881 : Int) * 1099511627776 < ((1381855411977 : Int)+1) * 85271523973116857292564753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63079288092798363948302416939343 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P02LogArgument / pow2z q11EdgeS004G036082P02LogK)) = N3.frac (1381855411977) 1099511627776 := root129_rdn_cert (1381855411977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P02LogDown = N3.frac (1381855411977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1381855411977 : Int) * 1099511627776 = (1381855411977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P02LogArgument / pow2z q11EdgeS004G036082P02LogK)) = q11EdgeS004G036082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P02LogUp_exact : rup (q11EdgeS004G036082P02LogArgument / pow2z q11EdgeS004G036082P02LogK) = q11EdgeS004G036082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogArgument = N3.frac (107168413605723088897012441740881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85271523973116857292564753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107168413605723088897012441740881 : Int) * 1 * (85271523973116857292564753125000 : Int) = (107168413605723088897012441740881 : Int) * 42635761986558428646282376562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P02LogArgument / pow2z q11EdgeS004G036082P02LogK) = N3.frac (107168413605723088897012441740881) (85271523973116857292564753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (85271523973116857292564753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1381855411978 : Int)-1) * 85271523973116857292564753125000 < (107168413605723088897012441740881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22192235880318493344262336185655 rfl
  have hInt18 : (107168413605723088897012441740881 : Int) * 1099511627776 ≤ (1381855411978 : Int) * 85271523973116857292564753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63079288092798363948302416939344 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P02LogArgument / pow2z q11EdgeS004G036082P02LogK)) = N3.frac (1381855411978) 1099511627776 := root129_rup_cert (1381855411978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P02LogUp = N3.frac (690927705989) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1381855411978 : Int) * 549755813888 = (690927705989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P02LogArgument / pow2z q11EdgeS004G036082P02LogK)) = q11EdgeS004G036082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P02LogY_exact : logCoordinate q11EdgeS004G036082P02LogDown = q11EdgeS004G036082P02LogY := by
  have hBridge1 : q11EdgeS004G036082P02LogDown = N3.frac (1381855411977) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1381855411977 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (282343784201 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P02LogDown - (1 : Rat)) = N3.frac (282343784201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1381855411977 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2481367039753 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P02LogDown + (1 : Rat)) = N3.frac (2481367039753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282343784201 : Int) * 1099511627776 * (2481367039753 : Int) = (282343784201 : Int) * 1099511627776 * (2481367039753 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P02LogDown - (1 : Rat)) / (q11EdgeS004G036082P02LogDown + (1 : Rat))) = N3.frac (282343784201) (2481367039753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P02LogDown = ((q11EdgeS004G036082P02LogDown - (1 : Rat)) / (q11EdgeS004G036082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P02LogDown = N3.frac (282343784201) (2481367039753) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt23 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282343784201 : Int) * 2481367039753 = (282343784201 : Int) * 2481367039753 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P02LogDown = q11EdgeS004G036082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P02LogH0 : Rat := ((4399468204638501106748744203812437891917318329333271316073775719493380994645620714416971302391237945642043253127738855617132916 : Rat) / 4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255)
def q11EdgeS004G036082P02LogH1 : Rat := ((239003346511518883704641589419359851678822538915893886614910115923960152146244972903137433258033136261 : Rat) / 711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695)
def q11EdgeS004G036082P02LogH2 : Rat := ((23324891415854285095108900929032668021151288905211299827570876953884618427296 : Rat) / 115545025789819017543402702416344392009957065195907026289960151548003941145855)
def q11EdgeS004G036082P02LogH3 : Rat := ((541624787629843639203851668152826832517655423189625 : Rat) / 3753178598478951594731127188913651857272720559390019)
def q11EdgeS004G036082P02LogH4 : Rat := ((68446468357990696820186708 : Rat) / 609561056211284061947799891)
def q11EdgeS004G036082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P02LogP1 : Rat := ((79718012476940857208401 : Rat) / 6157182385972566282301009)
def q11EdgeS004G036082P02LogP2 : Rat := ((6354961513273698183931776112308352122744976801 : Rat) / 37910894934130824189203304938521735932047682418081)
def q11EdgeS004G036082P02LogP3 : Rat := ((506604901205631622778206357033827465987249316822770930646234367305201 : Rat) / 233424294524886904128086267507766448504963768072539447050424548581826143729)
def q11EdgeS004G036082P02LogP4 : Rat := ((40385535835189932019203775118792239004663765515773172899833308699933288663413233878028193601 : Rat) / 1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561)
def q11EdgeS004G036082P02LogP5 : Rat := ((3219454649597613103042153763965387120006787329716176709257823998649304718859340043578947675495022691637809631642001 : Rat) / 8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049)
def q11EdgeS004G036082P02LogP6 : Rat := ((256648525925567776842329517211784189615861850348711767550845097395260611626691510115538529296450300802905504173974498700213439178681650401 : Rat) / 54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441)
theorem q11EdgeS004G036082P02LogH6_exact : hsum (q11EdgeS004G036082P02LogY ^ 2) 6 0 = q11EdgeS004G036082P02LogH6 := by
  have hBridge1 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt2 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge6 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge8 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P02LogH5_exact : hsum (q11EdgeS004G036082P02LogY ^ 2) 5 1 = q11EdgeS004G036082P02LogH5 := by
  have hBridge1 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt2 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge6 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge8 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79718012476940857208401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6157182385972566282301009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH6)) = q11EdgeS004G036082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 5 0 q11EdgeS004G036082P02LogH6 q11EdgeS004G036082P02LogH5 q11EdgeS004G036082P02LogH6_exact hBridge32
theorem q11EdgeS004G036082P02LogH4_exact : hsum (q11EdgeS004G036082P02LogY ^ 2) 4 2 = q11EdgeS004G036082P02LogH4 := by
  have hBridge1 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt2 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge6 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge8 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogH4 = N3.frac (68446468357990696820186708) (609561056211284061947799891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67729006245698229105311099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79718012476940857208401 : Int) * (1 : Int) * (67729006245698229105311099 : Int) = (79718012476940857208401 : Int) * 6157182385972566282301009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH5) = N3.frac (79718012476940857208401) (67729006245698229105311099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67729006245698229105311099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (609561056211284061947799891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67729006245698229105311099 + (79718012476940857208401 : Int) * 9) * (609561056211284061947799891 : Int) = (68446468357990696820186708 : Int) * 9 * 67729006245698229105311099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH5)) = N3.frac (68446468357990696820186708) (609561056211284061947799891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (609561056211284061947799891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (609561056211284061947799891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68446468357990696820186708 : Int) * 609561056211284061947799891 = (68446468357990696820186708 : Int) * 609561056211284061947799891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH5)) = q11EdgeS004G036082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 4 1 q11EdgeS004G036082P02LogH5 q11EdgeS004G036082P02LogH4 q11EdgeS004G036082P02LogH5_exact hBridge32
theorem q11EdgeS004G036082P02LogH3_exact : hsum (q11EdgeS004G036082P02LogY ^ 2) 3 3 = q11EdgeS004G036082P02LogH3 := by
  have hBridge1 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt2 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge6 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge8 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogH3 = N3.frac (541624787629843639203851668152826832517655423189625) (3753178598478951594731127188913651857272720559390019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P02LogH4 = N3.frac (68446468357990696820186708) (609561056211284061947799891) := rfl
  have hInt19 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (609561056211284061947799891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3753178598478951594731127188913651857272720559390019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79718012476940857208401 : Int) * (68446468357990696820186708 : Int) * (3753178598478951594731127188913651857272720559390019 : Int) = (5456416418564839956547784022305138621552486133908 : Int) * 6157182385972566282301009 * 609561056211284061947799891 := rfl
  have hBridge23 : ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH4) = N3.frac (5456416418564839956547784022305138621552486133908) (3753178598478951594731127188913651857272720559390019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3753178598478951594731127188913651857272720559390019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3753178598478951594731127188913651857272720559390019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3753178598478951594731127188913651857272720559390019 + (5456416418564839956547784022305138621552486133908 : Int) * 7) * (3753178598478951594731127188913651857272720559390019 : Int) = (541624787629843639203851668152826832517655423189625 : Int) * 7 * 3753178598478951594731127188913651857272720559390019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH4)) = N3.frac (541624787629843639203851668152826832517655423189625) (3753178598478951594731127188913651857272720559390019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3753178598478951594731127188913651857272720559390019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3753178598478951594731127188913651857272720559390019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (541624787629843639203851668152826832517655423189625 : Int) * 3753178598478951594731127188913651857272720559390019 = (541624787629843639203851668152826832517655423189625 : Int) * 3753178598478951594731127188913651857272720559390019 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH4)) = q11EdgeS004G036082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 3 2 q11EdgeS004G036082P02LogH4 q11EdgeS004G036082P02LogH3 q11EdgeS004G036082P02LogH4_exact hBridge32
theorem q11EdgeS004G036082P02LogH2_exact : hsum (q11EdgeS004G036082P02LogY ^ 2) 2 4 = q11EdgeS004G036082P02LogH2 := by
  have hBridge1 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt2 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge6 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge8 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogH2 = N3.frac (23324891415854285095108900929032668021151288905211299827570876953884618427296) (115545025789819017543402702416344392009957065195907026289960151548003941145855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P02LogH3 = N3.frac (541624787629843639203851668152826832517655423189625) (3753178598478951594731127188913651857272720559390019) := rfl
  have hInt19 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3753178598478951594731127188913651857272720559390019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23109005157963803508680540483268878401991413039181405257992030309600788229171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79718012476940857208401 : Int) * (541624787629843639203851668152826832517655423189625 : Int) * (23109005157963803508680540483268878401991413039181405257992030309600788229171 : Int) = (43177251578096317285672089152757923831975173205978913915769328856766039625 : Int) * 6157182385972566282301009 * 3753178598478951594731127188913651857272720559390019 := rfl
  have hBridge23 : ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH3) = N3.frac (43177251578096317285672089152757923831975173205978913915769328856766039625) (23109005157963803508680540483268878401991413039181405257992030309600788229171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23109005157963803508680540483268878401991413039181405257992030309600788229171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115545025789819017543402702416344392009957065195907026289960151548003941145855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23109005157963803508680540483268878401991413039181405257992030309600788229171 + (43177251578096317285672089152757923831975173205978913915769328856766039625 : Int) * 5) * (115545025789819017543402702416344392009957065195907026289960151548003941145855 : Int) = (23324891415854285095108900929032668021151288905211299827570876953884618427296 : Int) * 5 * 23109005157963803508680540483268878401991413039181405257992030309600788229171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH3)) = N3.frac (23324891415854285095108900929032668021151288905211299827570876953884618427296) (115545025789819017543402702416344392009957065195907026289960151548003941145855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115545025789819017543402702416344392009957065195907026289960151548003941145855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115545025789819017543402702416344392009957065195907026289960151548003941145855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23324891415854285095108900929032668021151288905211299827570876953884618427296 : Int) * 115545025789819017543402702416344392009957065195907026289960151548003941145855 = (23324891415854285095108900929032668021151288905211299827570876953884618427296 : Int) * 115545025789819017543402702416344392009957065195907026289960151548003941145855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH3)) = q11EdgeS004G036082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 2 3 q11EdgeS004G036082P02LogH3 q11EdgeS004G036082P02LogH2 q11EdgeS004G036082P02LogH3_exact hBridge32
theorem q11EdgeS004G036082P02LogH1_exact : hsum (q11EdgeS004G036082P02LogY ^ 2) 1 5 = q11EdgeS004G036082P02LogH1 := by
  have hBridge1 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt2 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge6 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge8 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogH1 = N3.frac (239003346511518883704641589419359851678822538915893886614910115923960152146244972903137433258033136261) (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P02LogH2 = N3.frac (23324891415854285095108900929032668021151288905211299827570876953884618427296) (115545025789819017543402702416344392009957065195907026289960151548003941145855) := rfl
  have hInt19 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115545025789819017543402702416344392009957065195907026289960151548003941145855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79718012476940857208401 : Int) * (23324891415854285095108900929032668021151288905211299827570876953884618427296 : Int) * (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 : Int) = (1859413984912362595633729321906451963228881632276828167571911964840843836395481375451054797538913696 : Int) * 6157182385972566282301009 * 115545025789819017543402702416344392009957065195907026289960151548003941145855 := rfl
  have hBridge23 : ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH2) = N3.frac (1859413984912362595633729321906451963228881632276828167571911964840843836395481375451054797538913696) (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 + (1859413984912362595633729321906451963228881632276828167571911964840843836395481375451054797538913696 : Int) * 3) * (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 : Int) = (239003346511518883704641589419359851678822538915893886614910115923960152146244972903137433258033136261 : Int) * 3 * 711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH2)) = N3.frac (239003346511518883704641589419359851678822538915893886614910115923960152146244972903137433258033136261) (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239003346511518883704641589419359851678822538915893886614910115923960152146244972903137433258033136261 : Int) * 711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 = (239003346511518883704641589419359851678822538915893886614910115923960152146244972903137433258033136261 : Int) * 711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH2)) = q11EdgeS004G036082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 1 4 q11EdgeS004G036082P02LogH2 q11EdgeS004G036082P02LogH1 q11EdgeS004G036082P02LogH2_exact hBridge32
theorem q11EdgeS004G036082P02LogH0_exact : hsum (q11EdgeS004G036082P02LogY ^ 2) 0 6 = q11EdgeS004G036082P02LogH0 := by
  have hBridge1 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt2 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge6 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge8 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P02LogH0 = N3.frac (4399468204638501106748744203812437891917318329333271316073775719493380994645620714416971302391237945642043253127738855617132916) (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P02LogH1 = N3.frac (239003346511518883704641589419359851678822538915893886614910115923960152146244972903137433258033136261) (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695) := rfl
  have hInt19 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79718012476940857208401 : Int) * (239003346511518883704641589419359851678822538915893886614910115923960152146244972903137433258033136261 : Int) * (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 : Int) = (19052871759235881470273535863153743106893227230842218755074621135934908027492967371981671117906828657705403503126479306928661 : Int) * 6157182385972566282301009 * 711431797579819563327023580292360199146780971850851175342014611877357924929548474583059135381482667695 := rfl
  have hBridge23 : ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH1) = N3.frac (19052871759235881470273535863153743106893227230842218755074621135934908027492967371981671117906828657705403503126479306928661) (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 + (19052871759235881470273535863153743106893227230842218755074621135934908027492967371981671117906828657705403503126479306928661 : Int) * 1) * (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 : Int) = (4399468204638501106748744203812437891917318329333271316073775719493380994645620714416971302391237945642043253127738855617132916 : Int) * 1 * 4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH1)) = N3.frac (4399468204638501106748744203812437891917318329333271316073775719493380994645620714416971302391237945642043253127738855617132916) (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4399468204638501106748744203812437891917318329333271316073775719493380994645620714416971302391237945642043253127738855617132916 : Int) * 4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 = (4399468204638501106748744203812437891917318329333271316073775719493380994645620714416971302391237945642043253127738855617132916 : Int) * 4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P02LogY ^ 2) * q11EdgeS004G036082P02LogH1)) = q11EdgeS004G036082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 0 5 q11EdgeS004G036082P02LogH1 q11EdgeS004G036082P02LogH0 q11EdgeS004G036082P02LogH1_exact hBridge32
theorem q11EdgeS004G036082P02LogP0_exact : (q11EdgeS004G036082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P02LogP0 := by
  have hBridge1 : q11EdgeS004G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P02LogP1_exact : (q11EdgeS004G036082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P02LogP1 := by
  have hBridge1 : q11EdgeS004G036082P02LogP1 = N3.frac (79718012476940857208401) (6157182385972566282301009) := rfl
  have hBridge2 : q11EdgeS004G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt4 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge8 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge10 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79718012476940857208401 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 1 * 6157182385972566282301009 := rfl
  have hBridge15 : (q11EdgeS004G036082P02LogP0 * (q11EdgeS004G036082P02LogY ^ 2)) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79718012476940857208401 : Int) * 6157182385972566282301009 = (79718012476940857208401 : Int) * 6157182385972566282301009 := rfl
  have hBridge19 : (q11EdgeS004G036082P02LogP0 * (q11EdgeS004G036082P02LogY ^ 2)) = q11EdgeS004G036082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 0 q11EdgeS004G036082P02LogP0 q11EdgeS004G036082P02LogP1 q11EdgeS004G036082P02LogP0_exact hBridge19
theorem q11EdgeS004G036082P02LogP2_exact : (q11EdgeS004G036082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P02LogP2 := by
  have hBridge1 : q11EdgeS004G036082P02LogP2 = N3.frac (6354961513273698183931776112308352122744976801) (37910894934130824189203304938521735932047682418081) := rfl
  have hBridge2 : q11EdgeS004G036082P02LogP1 = N3.frac (79718012476940857208401) (6157182385972566282301009) := rfl
  have hBridge3 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt4 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge8 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge10 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge9.trans hBridge8
  have hInt11 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37910894934130824189203304938521735932047682418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79718012476940857208401 : Int) * (79718012476940857208401 : Int) * (37910894934130824189203304938521735932047682418081 : Int) = (6354961513273698183931776112308352122744976801 : Int) * 6157182385972566282301009 * 6157182385972566282301009 := rfl
  have hBridge15 : (q11EdgeS004G036082P02LogP1 * (q11EdgeS004G036082P02LogY ^ 2)) = N3.frac (6354961513273698183931776112308352122744976801) (37910894934130824189203304938521735932047682418081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37910894934130824189203304938521735932047682418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37910894934130824189203304938521735932047682418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6354961513273698183931776112308352122744976801 : Int) * 37910894934130824189203304938521735932047682418081 = (6354961513273698183931776112308352122744976801 : Int) * 37910894934130824189203304938521735932047682418081 := rfl
  have hBridge19 : (q11EdgeS004G036082P02LogP1 * (q11EdgeS004G036082P02LogY ^ 2)) = q11EdgeS004G036082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 1 q11EdgeS004G036082P02LogP1 q11EdgeS004G036082P02LogP2 q11EdgeS004G036082P02LogP1_exact hBridge19
theorem q11EdgeS004G036082P02LogP3_exact : (q11EdgeS004G036082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P02LogP3 := by
  have hBridge1 : q11EdgeS004G036082P02LogP3 = N3.frac (506604901205631622778206357033827465987249316822770930646234367305201) (233424294524886904128086267507766448504963768072539447050424548581826143729) := rfl
  have hBridge2 : q11EdgeS004G036082P02LogP2 = N3.frac (6354961513273698183931776112308352122744976801) (37910894934130824189203304938521735932047682418081) := rfl
  have hBridge3 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt4 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge8 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge10 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge9.trans hBridge8
  have hInt11 : (37910894934130824189203304938521735932047682418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (233424294524886904128086267507766448504963768072539447050424548581826143729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6354961513273698183931776112308352122744976801 : Int) * (79718012476940857208401 : Int) * (233424294524886904128086267507766448504963768072539447050424548581826143729 : Int) = (506604901205631622778206357033827465987249316822770930646234367305201 : Int) * 37910894934130824189203304938521735932047682418081 * 6157182385972566282301009 := rfl
  have hBridge15 : (q11EdgeS004G036082P02LogP2 * (q11EdgeS004G036082P02LogY ^ 2)) = N3.frac (506604901205631622778206357033827465987249316822770930646234367305201) (233424294524886904128086267507766448504963768072539447050424548581826143729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (233424294524886904128086267507766448504963768072539447050424548581826143729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (233424294524886904128086267507766448504963768072539447050424548581826143729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (506604901205631622778206357033827465987249316822770930646234367305201 : Int) * 233424294524886904128086267507766448504963768072539447050424548581826143729 = (506604901205631622778206357033827465987249316822770930646234367305201 : Int) * 233424294524886904128086267507766448504963768072539447050424548581826143729 := rfl
  have hBridge19 : (q11EdgeS004G036082P02LogP2 * (q11EdgeS004G036082P02LogY ^ 2)) = q11EdgeS004G036082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 2 q11EdgeS004G036082P02LogP2 q11EdgeS004G036082P02LogP3 q11EdgeS004G036082P02LogP2_exact hBridge19
theorem q11EdgeS004G036082P02LogP4_exact : (q11EdgeS004G036082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P02LogP4 := by
  have hBridge1 : q11EdgeS004G036082P02LogP4 = N3.frac (40385535835189932019203775118792239004663765515773172899833308699933288663413233878028193601) (1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561) := rfl
  have hBridge2 : q11EdgeS004G036082P02LogP3 = N3.frac (506604901205631622778206357033827465987249316822770930646234367305201) (233424294524886904128086267507766448504963768072539447050424548581826143729) := rfl
  have hBridge3 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt4 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge8 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge10 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge9.trans hBridge8
  have hInt11 : (233424294524886904128086267507766448504963768072539447050424548581826143729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (506604901205631622778206357033827465987249316822770930646234367305201 : Int) * (79718012476940857208401 : Int) * (1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561 : Int) = (40385535835189932019203775118792239004663765515773172899833308699933288663413233878028193601 : Int) * 233424294524886904128086267507766448504963768072539447050424548581826143729 * 6157182385972566282301009 := rfl
  have hBridge15 : (q11EdgeS004G036082P02LogP3 * (q11EdgeS004G036082P02LogY ^ 2)) = N3.frac (40385535835189932019203775118792239004663765515773172899833308699933288663413233878028193601) (1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40385535835189932019203775118792239004663765515773172899833308699933288663413233878028193601 : Int) * 1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561 = (40385535835189932019203775118792239004663765515773172899833308699933288663413233878028193601 : Int) * 1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561 := rfl
  have hBridge19 : (q11EdgeS004G036082P02LogP3 * (q11EdgeS004G036082P02LogY ^ 2)) = q11EdgeS004G036082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 3 q11EdgeS004G036082P02LogP3 q11EdgeS004G036082P02LogP4 q11EdgeS004G036082P02LogP3_exact hBridge19
theorem q11EdgeS004G036082P02LogP5_exact : (q11EdgeS004G036082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P02LogP5 := by
  have hBridge1 : q11EdgeS004G036082P02LogP5 = N3.frac (3219454649597613103042153763965387120006787329716176709257823998649304718859340043578947675495022691637809631642001) (8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049) := rfl
  have hBridge2 : q11EdgeS004G036082P02LogP4 = N3.frac (40385535835189932019203775118792239004663765515773172899833308699933288663413233878028193601) (1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561) := rfl
  have hBridge3 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt4 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge8 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge10 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge9.trans hBridge8
  have hInt11 : (1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40385535835189932019203775118792239004663765515773172899833308699933288663413233878028193601 : Int) * (79718012476940857208401 : Int) * (8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049 : Int) = (3219454649597613103042153763965387120006787329716176709257823998649304718859340043578947675495022691637809631642001 : Int) * 1437235954706706188539441576348202422518749438082527626953564872479510959453633281985978051275722561 * 6157182385972566282301009 := rfl
  have hBridge15 : (q11EdgeS004G036082P02LogP4 * (q11EdgeS004G036082P02LogY ^ 2)) = N3.frac (3219454649597613103042153763965387120006787329716176709257823998649304718859340043578947675495022691637809631642001) (8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3219454649597613103042153763965387120006787329716176709257823998649304718859340043578947675495022691637809631642001 : Int) * 8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049 = (3219454649597613103042153763965387120006787329716176709257823998649304718859340043578947675495022691637809631642001 : Int) * 8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049 := rfl
  have hBridge19 : (q11EdgeS004G036082P02LogP4 * (q11EdgeS004G036082P02LogY ^ 2)) = q11EdgeS004G036082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 4 q11EdgeS004G036082P02LogP4 q11EdgeS004G036082P02LogP5 q11EdgeS004G036082P02LogP4_exact hBridge19
theorem q11EdgeS004G036082P02LogP6_exact : (q11EdgeS004G036082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P02LogP6 := by
  have hBridge1 : q11EdgeS004G036082P02LogP6 = N3.frac (256648525925567776842329517211784189615861850348711767550845097395260611626691510115538529296450300802905504173974498700213439178681650401) (54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441) := rfl
  have hBridge2 : q11EdgeS004G036082P02LogP5 = N3.frac (3219454649597613103042153763965387120006787329716176709257823998649304718859340043578947675495022691637809631642001) (8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049) := rfl
  have hBridge3 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hInt4 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge8 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge10 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge9.trans hBridge8
  have hInt11 : (8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3219454649597613103042153763965387120006787329716176709257823998649304718859340043578947675495022691637809631642001 : Int) * (79718012476940857208401 : Int) * (54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441 : Int) = (256648525925567776842329517211784189615861850348711767550845097395260611626691510115538529296450300802905504173974498700213439178681650401 : Int) * 8849323904806596414703981147372291209718030509297836560239800198701911286097227771808059861158244680776440100251742174364049 * 6157182385972566282301009 := rfl
  have hBridge15 : (q11EdgeS004G036082P02LogP5 * (q11EdgeS004G036082P02LogY ^ 2)) = N3.frac (256648525925567776842329517211784189615861850348711767550845097395260611626691510115538529296450300802905504173974498700213439178681650401) (54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256648525925567776842329517211784189615861850348711767550845097395260611626691510115538529296450300802905504173974498700213439178681650401 : Int) * 54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441 = (256648525925567776842329517211784189615861850348711767550845097395260611626691510115538529296450300802905504173974498700213439178681650401 : Int) * 54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441 := rfl
  have hBridge19 : (q11EdgeS004G036082P02LogP5 * (q11EdgeS004G036082P02LogY ^ 2)) = q11EdgeS004G036082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02LogY ^ 2) 5 q11EdgeS004G036082P02LogP5 q11EdgeS004G036082P02LogP6 q11EdgeS004G036082P02LogP5_exact hBridge19
def q11EdgeS004G036082P02LogPositive : QI := ⟨((506714426077 : Rat) / 549755813888), ((506714426079 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082P02LogPositive_exact : logPos q11EdgeS004G036082P02LogArgument q11EdgeS004G036082P02LogK = q11EdgeS004G036082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P02LogArgument q11EdgeS004G036082P02LogK q11EdgeS004G036082P02LogDown q11EdgeS004G036082P02LogUp q11EdgeS004G036082P02LogY q11EdgeS004G036082P02LogH0 q11EdgeS004G036082P02LogP6 q11EdgeS004G036082P02LogPositive
    q11EdgeS004G036082P02LogDown_exact q11EdgeS004G036082P02LogUp_exact q11EdgeS004G036082P02LogY_exact q11EdgeS004G036082P02LogH0_exact q11EdgeS004G036082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P02LogDown = N3.frac (1381855411977) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P02LogUp = N3.frac (690927705989) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G036082P02LogY = N3.frac (282343784201) (2481367039753) := rfl
  have hBridge7 : q11EdgeS004G036082P02LogH0 = N3.frac (4399468204638501106748744203812437891917318329333271316073775719493380994645620714416971302391237945642043253127738855617132916) (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255) := rfl
  have hBridge8 : q11EdgeS004G036082P02LogP6 = N3.frac (256648525925567776842329517211784189615861850348711767550845097395260611626691510115538529296450300802905504173974498700213439178681650401) (54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1381855411977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381855411976 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2481367039753 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2481367039752 rfl
  have hInt15 : (0 : Int) * 2481367039753 ≤ (282343784201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282343784201 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G036082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282343784201 : Int) * (4399468204638501106748744203812437891917318329333271316073775719493380994645620714416971302391237945642043253127738855617132916 : Int) * (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 : Int) = (1242162501369613863699967098208968525635218688511895004674917394339912672600097871461040794934361601797599628653806317737446472713437860116 : Int) * 2481367039753 * 4380415332879265225278470667949284148810425102102429097318701098357446086618127747044989631273331116984337849624612376310204255 := rfl
  have hBridge21 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0) = N3.frac (1242162501369613863699967098208968525635218688511895004674917394339912672600097871461040794934361601797599628653806317737446472713437860116) (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1242162501369613863699967098208968525635218688511895004674917394339912672600097871461040794934361601797599628653806317737446472713437860116 : Int) * (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 : Int) = (2484325002739227727399934196417937051270437377023790009349834788679825345200195742922081589868723203595199257307612635474892945426875720232 : Int) * 1 * 10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) = N3.frac (2484325002739227727399934196417937051270437377023790009349834788679825345200195742922081589868723203595199257307612635474892945426875720232) (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (135202000920673990301827312506064656067042292593842036642240193710559816317883222806768311187730963865382850075462845494655926806718045285516317285901034256356073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282343784201 : Int) * (256648525925567776842329517211784189615861850348711767550845097395260611626691510115538529296450300802905504173974498700213439178681650401 : Int) * (135202000920673990301827312506064656067042292593842036642240193710559816317883222806768311187730963865382850075462845494655926806718045285516317285901034256356073 : Int) = (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601 : Int) * 2481367039753 * 54486901274441146327394707253357870328857792261587351192853867138976232029426147337733868497000439477160927641854062276169300688757380510558966025441 := rfl
  have hBridge31 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) = N3.frac (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601) (135202000920673990301827312506064656067042292593842036642240193710559816317883222806768311187730963865382850075462845494655926806718045285516317285901034256356073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2481367039753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (282343784201 : Int) * (282343784201 : Int) * (6157182385972566282301009 : Int) = (79718012476940857208401 : Int) * 2481367039753 * 2481367039753 := rfl
  have hBridge36 : (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) = N3.frac (79718012476940857208401) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G036082P02LogY ^ 2) = (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogY) := pow_two q11EdgeS004G036082P02LogY
  have hBridge38 : (q11EdgeS004G036082P02LogY ^ 2) = N3.frac (79718012476940857208401) (6157182385972566282301009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6157182385972566282301009 - (79718012476940857208401 : Int) * 1) * (6157182385972566282301009 : Int) = (6077464373495625425092608 : Int) * 1 * 6157182385972566282301009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2)) = N3.frac (6077464373495625425092608) (6157182385972566282301009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (135202000920673990301827312506064656067042292593842036642240193710559816317883222806768311187730963865382850075462845494655926806718045285516317285901034256356073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6157182385972566282301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (133451519268407781041309272366846691258412784108800840558641434153059218668166465644378333902713054705978210131380025224394922515506849635653463919210614935781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6077464373495625425092608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601 : Int) * 6157182385972566282301009 * (133451519268407781041309272366846691258412784108800840558641434153059218668166465644378333902713054705978210131380025224394922515506849635653463919210614935781376 : Int) = (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601 : Int) * 135202000920673990301827312506064656067042292593842036642240193710559816317883222806768311187730963865382850075462845494655926806718045285516317285901034256356073 * (6077464373495625425092608 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))) = N3.frac (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601) (133451519268407781041309272366846691258412784108800840558641434153059218668166465644378333902713054705978210131380025224394922515506849635653463919210614935781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (133451519268407781041309272366846691258412784108800840558641434153059218668166465644378333902713054705978210131380025224394922515506849635653463919210614935781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601 : Int) * (66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688 : Int) = (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601 : Int) * 1 * 133451519268407781041309272366846691258412784108800840558641434153059218668166465644378333902713054705978210131380025224394922515506849635653463919210614935781376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2)))) = N3.frac (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601) (66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G036082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G036082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G036082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((690927705989 : Int) * 1099511627776 - (1381855411977 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G036082P02LogUp - q11EdgeS004G036082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1381855411977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1381855411977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1381855411977 : Int) = (1 : Int) * 1099511627776 * (1381855411977 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G036082P02LogUp - q11EdgeS004G036082P02LogDown) / q11EdgeS004G036082P02LogDown) = N3.frac (1) (1381855411977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2484325002739227727399934196417937051270437377023790009349834788679825345200195742922081589868723203595199257307612635474892945426875720232 : Int) * 66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688 - (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601 : Int) * 10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015) * (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) = (2516399449376723345583073558023501544899634239394678077816073544194506565612050746591651454575497726528414443783750942377893841636492072363331098735594120145965011 : Int) * 10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 * 66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) = N3.frac (2516399449376723345583073558023501544899634239394678077816073544194506565612050746591651454575497726528414443783750942377893841636492072363331098735594120145965011) (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G036082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2516399449376723345583073558023501544899634239394678077816073544194506565612050746591651454575497726528414443783750942377893841636492072363331098735594120145965011 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520) * (1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 : Int) = (967767415615998651401818733156122008053594718078710881372977066710655348240936460142738756445757235319750310036750992334567943343581931751128495285924855855339571015925073045859 : Int) * 11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) + ((q11EdgeS004G036082P02LogK : Rat) * L2.lo)) = N3.frac (967767415615998651401818733156122008053594718078710881372977066710655348240936460142738756445757235319750310036750992334567943343581931751128495285924855855339571015925073045859) (1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2484325002739227727399934196417937051270437377023790009349834788679825345200195742922081589868723203595199257307612635474892945426875720232 : Int) * 66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688 + (72463116019433262173170010409776510447084563361485231895725082474146289329281859303660419092577880085217088704291760621490218264105730580498469114601 : Int) * 10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015) * (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) = (2516399449400636173869486534540647648334860487842215983725363670720095842828519022070314468145705664828965144211872581650310122641583844390485989827158614953783341 : Int) * 10869418227435274442202993426412355823469170871989427265804277294038245686616918074632217114663284625766807350387858074494938397076134749015 * 66725759634203890520654636183423345629206392054400420279320717076529609334083232822189166951356527352989105065690012612197461257753424817826731959605307467890688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) = N3.frac (2516399449400636173869486534540647648334860487842215983725363670720095842828519022070314468145705664828965144211872581650310122641583844390485989827158614953783341) (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1381855411977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2516399449400636173869486534540647648334860487842215983725363670720095842828519022070314468145705664828965144211872581650310122641583844390485989827158614953783341 : Int) * 1381855411977 + (1 : Int) * 11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520) * (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) = (2516399449408603541688303523329732917490656805857723651037906457717753454794779867467175520392891868090481993623219019878320492919206507581180673265086481528877101 : Int) * 11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 * 1381855411977 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) + ((q11EdgeS004G036082P02LogUp - q11EdgeS004G036082P02LogDown) / q11EdgeS004G036082P02LogDown)) = N3.frac (2516399449408603541688303523329732917490656805857723651037906457717753454794779867467175520392891868090481993623219019878320492919206507581180673265086481528877101) (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G036082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2516399449408603541688303523329732917490656805857723651037906457717753454794779867467175520392891868090481993623219019878320492919206507581180673265086481528877101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520) * (1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 : Int) = (967767415619038983825623942854405681771754449126656898185363767170347631731004613447139338888757826118865372977962874402598286744399162671811607967983350087312599272659432380061 : Int) * 11009750339643641935908014970264852028819054688976069346087918317627385540123733415661212546973827013243202335838852081012581107529315094941410773334875732201963520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) + ((q11EdgeS004G036082P02LogUp - q11EdgeS004G036082P02LogDown) / q11EdgeS004G036082P02LogDown)) + ((q11EdgeS004G036082P02LogK : Rat) * L2.hi)) = N3.frac (967767415619038983825623942854405681771754449126656898185363767170347631731004613447139338888757826118865372977962874402598286744399162671811607967983350087312599272659432380061) (1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1013428852154 : Int) * 1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 ≤ (967767415615998651401818733156122008053594718078710881372977066710655348240936460142738756445757235319750310036750992334567943343581931751128495285924855855339571015925073045859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724995062748638424479454188269461905382153350141611050605532369551121137407295383784138908076347952570123633356002816653272465803620894907806779144707000337327083104131386179584 rfl
  have hInt114 : (967767415615998651401818733156122008053594718078710881372977066710655348240936460142738756445757235319750310036750992334567943343581931751128495285924855855339571015925073045859 : Int) * 1099511627776 < ((1013428852154 : Int)+1) * 1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324976550147674473766167966945310512527378690356747613534016725376417309030896355838092818281477041826391481985074232698665887499269414897244144520804677614672916895868613820415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) + ((q11EdgeS004G036082P02LogK : Rat) * L2.lo))) = N3.frac (1013428852154) 1099511627776 := root129_rdn_cert (1013428852154 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1013428852158 : Int)-1) * 1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 < (967767415619038983825623942854405681771754449126656898185363767170347631731004613447139338888757826118865372977962874402598286744399162671811607967983350087312599272659432380061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917961076337917337051491645884220787355048475409298880196875180999791366992517790783510056267564444193148934065359711390270584164118336417218151592343209171366148681071996174335 rfl
  have hInt118 : (967767415619038983825623942854405681771754449126656898185363767170347631731004613447139338888757826118865372977962874402598286744399162671811607967983350087312599272659432380061 : Int) * 1099511627776 ≤ (1013428852158 : Int) * 1049971612896312898245622155214772417909532040498358664139549094927538446438191739622231726357824994396515115341077049351938353302890309805050923665511677952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132010536558395561194130509330551630554483565089059783942673913927747079445673948838721670090260550203366181275717337961667769138771973387832772073168468780633851318928003825664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) + ((q11EdgeS004G036082P02LogUp - q11EdgeS004G036082P02LogDown) / q11EdgeS004G036082P02LogDown)) + ((q11EdgeS004G036082P02LogK : Rat) * L2.hi))) = N3.frac (1013428852158) 1099511627776 := root129_rup_cert (1013428852158 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G036082P02LogPositive.lo = N3.frac (506714426077) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G036082P02LogPositive.hi = N3.frac (506714426079) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1013428852154 : Int) * 549755813888 = (506714426077 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) + ((q11EdgeS004G036082P02LogK : Rat) * L2.lo))) = q11EdgeS004G036082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1013428852158 : Int) * 549755813888 = (506714426079 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P02LogY * q11EdgeS004G036082P02LogP6) / ((1 : Rat) - (q11EdgeS004G036082P02LogY ^ 2))))) + ((q11EdgeS004G036082P02LogUp - q11EdgeS004G036082P02LogDown) / q11EdgeS004G036082P02LogDown)) + ((q11EdgeS004G036082P02LogK : Rat) * L2.hi))) = q11EdgeS004G036082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G036082P02LogValue : QI := ⟨((506714426077 : Rat) / 549755813888), ((506714426079 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082P02LogValue_exact : logI q11EdgeS004G036082P02LogArgument = q11EdgeS004G036082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P02LogArgument q11EdgeS004G036082P02LogK q11EdgeS004G036082P02LogPositive q11EdgeS004G036082P02LogValue q11EdgeS004G036082P02LogK_exact q11EdgeS004G036082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P02LogArgument = N3.frac (107168413605723088897012441740881) (42635761986558428646282376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42635761986558428646282376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42635761986558428646282376562499 rfl
  have hInt7 : (0 : Int) * 42635761986558428646282376562500 < (107168413605723088897012441740881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107168413605723088897012441740880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P02LogPositive.lo = N3.frac (506714426077) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G036082P02LogPositive.hi = N3.frac (506714426079) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G036082P02LogValue.lo = N3.frac (506714426077) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G036082P02LogValue.hi = N3.frac (506714426079) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (506714426077 : Int) * 549755813888 = (506714426077 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G036082P02LogPositive.lo = q11EdgeS004G036082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (506714426079 : Int) * 549755813888 = (506714426079 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G036082P02LogPositive.hi = q11EdgeS004G036082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P02AtanMagnitude : Rat := ((7945268593434359 : Rat) / 6636348437500000)
def q11EdgeS004G036082P02AtanReduced : Rat := ((6636348437500000 : Rat) / 7945268593434359)
def q11EdgeS004G036082P02AtanRatio : Rat := ((2709587969696923 : Rat) / 51690119686237436)
def q11EdgeS004G036082P02AtanDown : Rat := ((14409056785 : Rat) / 274877906944)
def q11EdgeS004G036082P02AtanUp : Rat := ((57636227141 : Rat) / 1099511627776)
def q11EdgeS004G036082P02AtanIndex : Nat := 3
theorem q11EdgeS004G036082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P02AtanArgument = q11EdgeS004G036082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P02AtanArgument = N3.frac (7945268593434359) (6636348437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (0 : Int) * 6636348437500000 ≤ (7945268593434359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7945268593434359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P02AtanMagnitude = N3.frac (7945268593434359) (6636348437500000) := rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7945268593434359 : Int) * 6636348437500000 = (7945268593434359 : Int) * 6636348437500000 := rfl
  have hBridge11 : q11EdgeS004G036082P02AtanArgument = q11EdgeS004G036082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P02AtanMagnitude = q11EdgeS004G036082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P02AtanMagnitude = N3.frac (7945268593434359) (6636348437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (1 : Int) * 6636348437500000 < (7945268593434359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1308920155934358 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6636348437500000 * (7945268593434359 : Int) = (6636348437500000 : Int) * 1 * (7945268593434359 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082P02AtanMagnitude) = N3.frac (6636348437500000) (7945268593434359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082P02AtanReduced = N3.frac (6636348437500000) (7945268593434359) := rfl
  have hInt14 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6636348437500000 : Int) * 7945268593434359 = (6636348437500000 : Int) * 7945268593434359 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082P02AtanMagnitude) = q11EdgeS004G036082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082P02AtanIndex_exact : atIdx q11EdgeS004G036082P02AtanReduced = q11EdgeS004G036082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P02AtanReduced = N3.frac (6636348437500000) (7945268593434359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7945268593434359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7945268593434358 rfl
  have hInt12 : (1 : Int) * 7945268593434359 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45145518906565641 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7945268593434359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7945268593434358 rfl
  have hInt24 : (3 : Int) * 7945268593434359 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29254981719696923 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7945268593434359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7945268593434358 rfl
  have hInt36 : (5 : Int) * 7945268593434359 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13364444532828205 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G036082P02AtanIndex]
theorem q11EdgeS004G036082P02AtanRatio_exact : (q11EdgeS004G036082P02AtanReduced - (q11EdgeS004G036082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P02AtanReduced * ((q11EdgeS004G036082P02AtanIndex : Rat) / 4)) = q11EdgeS004G036082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P02AtanReduced = N3.frac (6636348437500000) (7945268593434359) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G036082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G036082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31781074373737436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6636348437500000 : Int) * 4 - (3 : Int) * 7945268593434359) * (31781074373737436 : Int) = (2709587969696923 : Int) * 7945268593434359 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082P02AtanReduced - ((q11EdgeS004G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2709587969696923) (31781074373737436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6636348437500000 : Int) * (3 : Int) * (7945268593434359 : Int) = (4977261328125000 : Int) * 7945268593434359 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082P02AtanReduced * ((q11EdgeS004G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4977261328125000) (7945268593434359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7945268593434359 + (4977261328125000 : Int) * 1) * (7945268593434359 : Int) = (12922529921559359 : Int) * 1 * 7945268593434359 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P02AtanReduced * ((q11EdgeS004G036082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12922529921559359) (7945268593434359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31781074373737436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7945268593434359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51690119686237436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12922529921559359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2709587969696923 : Int) * 7945268593434359 * (51690119686237436 : Int) = (2709587969696923 : Int) * 31781074373737436 * (12922529921559359 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P02AtanReduced - ((q11EdgeS004G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P02AtanReduced * ((q11EdgeS004G036082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2709587969696923) (51690119686237436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P02AtanRatio = N3.frac (2709587969696923) (51690119686237436) := rfl
  have hInt35 : (51690119686237436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51690119686237436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2709587969696923 : Int) * 51690119686237436 = (2709587969696923 : Int) * 51690119686237436 := rfl
  have hBridge38 : ((q11EdgeS004G036082P02AtanReduced - ((q11EdgeS004G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P02AtanReduced * ((q11EdgeS004G036082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P02AtanDown_exact : rdn q11EdgeS004G036082P02AtanRatio = q11EdgeS004G036082P02AtanDown := by
  have hBridge1 : q11EdgeS004G036082P02AtanRatio = N3.frac (2709587969696923) (51690119686237436) := rfl
  have hInt2 : 0 < (51690119686237436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57636227140 : Int) * 51690119686237436 ≤ (2709587969696923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33964375841320208 rfl
  have hInt4 : (2709587969696923 : Int) * 1099511627776 < ((57636227140 : Int)+1) * 51690119686237436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17725743844917227 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P02AtanRatio) = N3.frac (57636227140) 1099511627776 := root129_rdn_cert (57636227140 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57636227140 : Int) * 274877906944 = (14409056785 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P02AtanRatio) = q11EdgeS004G036082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P02AtanUp_exact : rup q11EdgeS004G036082P02AtanRatio = q11EdgeS004G036082P02AtanUp := by
  have hBridge1 : q11EdgeS004G036082P02AtanRatio = N3.frac (2709587969696923) (51690119686237436) := rfl
  have hInt2 : 0 < (51690119686237436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57636227141 : Int)-1) * 51690119686237436 < (2709587969696923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33964375841320207 rfl
  have hInt4 : (2709587969696923 : Int) * 1099511627776 ≤ (57636227141 : Int) * 51690119686237436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17725743844917228 rfl
  have hBridge5 : (rup q11EdgeS004G036082P02AtanRatio) = N3.frac (57636227141) 1099511627776 := root129_rup_cert (57636227141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P02AtanUp = N3.frac (57636227141) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57636227141 : Int) * 1099511627776 = (57636227141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P02AtanRatio) = q11EdgeS004G036082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P02AtanH0 : Rat := ((1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G036082P02AtanH1 : Rat := ((7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G036082P02AtanH2 : Rat := ((298346413361863867993739899728330407882377272736063706054210206100148133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G036082P02AtanH3 : Rat := ((563984872757689471787510472558068813459408929279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G036082P02AtanH4 : Rat := ((829267912728157366784471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G036082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P02AtanP1 : Rat := ((207620917433354536225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G036082P02AtanP2 : Rat := ((43106445355867821582084590716784837250625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G036082P02AtanP3 : Rat := ((8949799732076042083165198400293868780461754792981700966390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G036082P02AtanP4 : Rat := ((1858165631218418483237791227739583538496602622616016008524063649904968609062890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G036082P02AtanP5 : Rat := ((385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G036082P02AtanP6 : Rat := ((80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G036082P02AtanH6_exact : hsum (-q11EdgeS004G036082P02AtanDown ^ 2) 6 0 = q11EdgeS004G036082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge8 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (-207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P02AtanH5_exact : hsum (-q11EdgeS004G036082P02AtanDown ^ 2) 5 1 = q11EdgeS004G036082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge8 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (-207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-207620917433354536225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH6)) = q11EdgeS004G036082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P02AtanDown ^ 2) 5 0 q11EdgeS004G036082P02AtanH6 q11EdgeS004G036082P02AtanH5 q11EdgeS004G036082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c81a6b95e88e8ddf : q11EdgeS004G036082P02AtanH4 = N3.frac (829267912728157366784471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanH4_exact : hsum (-q11EdgeS004G036082P02AtanDown ^ 2) 4 2 = q11EdgeS004G036082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge8 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (-207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P02AtanH4 = N3.frac (829267912728157366784471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c81a6b95e88e8ddf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-207620917433354536225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-207620917433354536225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH5) = N3.frac (-207620917433354536225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-207620917433354536225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829267912728157366784471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH5)) = N3.frac (829267912728157366784471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829267912728157366784471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829267912728157366784471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH5)) = q11EdgeS004G036082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P02AtanDown ^ 2) 4 1 q11EdgeS004G036082P02AtanH5 q11EdgeS004G036082P02AtanH4 q11EdgeS004G036082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e39af2af0cfec3ef : q11EdgeS004G036082P02AtanH3 = N3.frac (563984872757689471787510472558068813459408929279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanH3_exact : hsum (-q11EdgeS004G036082P02AtanDown ^ 2) 3 3 = q11EdgeS004G036082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge8 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (-207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P02AtanH3 = N3.frac (563984872757689471787510472558068813459408929279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e39af2af0cfec3ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P02AtanH4 = N3.frac (829267912728157366784471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c81a6b95e88e8ddf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-207620917433354536225 : Int) * (829267912728157366784471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-172173364838663015938681620561608649736961975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH4) = N3.frac (-172173364838663015938681620561608649736961975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-172173364838663015938681620561608649736961975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563984872757689471787510472558068813459408929279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH4)) = N3.frac (563984872757689471787510472558068813459408929279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563984872757689471787510472558068813459408929279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563984872757689471787510472558068813459408929279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH4)) = q11EdgeS004G036082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P02AtanDown ^ 2) 3 2 q11EdgeS004G036082P02AtanH4 q11EdgeS004G036082P02AtanH3 q11EdgeS004G036082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e64649adc16bcf87 : q11EdgeS004G036082P02AtanH2 = N3.frac (298346413361863867993739899728330407882377272736063706054210206100148133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanH2_exact : hsum (-q11EdgeS004G036082P02AtanDown ^ 2) 2 4 = q11EdgeS004G036082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge8 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (-207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P02AtanH2 = N3.frac (298346413361863867993739899728330407882377272736063706054210206100148133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e64649adc16bcf87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P02AtanH3 = N3.frac (563984872757689471787510472558068813459408929279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e39af2af0cfec3ef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-207620917433354536225 : Int) * (563984872757689471787510472558068813459408929279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-117095056700485209905592711308651405382276924213232323253324868631775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH3) = N3.frac (-117095056700485209905592711308651405382276924213232323253324868631775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-117095056700485209905592711308651405382276924213232323253324868631775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298346413361863867993739899728330407882377272736063706054210206100148133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH3)) = N3.frac (298346413361863867993739899728330407882377272736063706054210206100148133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298346413361863867993739899728330407882377272736063706054210206100148133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298346413361863867993739899728330407882377272736063706054210206100148133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH3)) = q11EdgeS004G036082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P02AtanDown ^ 2) 2 3 q11EdgeS004G036082P02AtanH3 q11EdgeS004G036082P02AtanH2 q11EdgeS004G036082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c00b6d5ecb9949e1 : q11EdgeS004G036082P02AtanH1 = N3.frac (7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanH1_exact : hsum (-q11EdgeS004G036082P02AtanDown ^ 2) 1 5 = q11EdgeS004G036082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge8 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (-207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P02AtanH1 = N3.frac (7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c00b6d5ecb9949e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P02AtanH2 = N3.frac (298346413361863867993739899728330407882377272736063706054210206100148133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e64649adc16bcf87
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-207620917433354536225 : Int) * (298346413361863867993739899728330407882377272736063706054210206100148133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-12388591211028200139769977571419157122714364981370666599682159774089747556497864216002923585 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH2) = N3.frac (-12388591211028200139769977571419157122714364981370666599682159774089747556497864216002923585) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-12388591211028200139769977571419157122714364981370666599682159774089747556497864216002923585 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH2)) = N3.frac (7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH2)) = q11EdgeS004G036082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P02AtanDown ^ 2) 1 4 q11EdgeS004G036082P02AtanH2 q11EdgeS004G036082P02AtanH1 q11EdgeS004G036082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_49a5ebc095ef5234 : q11EdgeS004G036082P02AtanH0 = N3.frac (1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanH0_exact : hsum (-q11EdgeS004G036082P02AtanDown ^ 2) 0 6 = q11EdgeS004G036082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge8 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (-207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P02AtanH0 = N3.frac (1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_49a5ebc095ef5234
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P02AtanH1 = N3.frac (7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c00b6d5ecb9949e1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-207620917433354536225 : Int) * (7516496377321232374708405286789642526123512818007929715751492941039703536368794601837833778111 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-1560581873743920070837981976838129960042023842577852825171543518879574482444653980732812339546698337358931961570975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH1) = N3.frac (-1560581873743920070837981976838129960042023842577852825171543518879574482444653980732812339546698337358931961570975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-1560581873743920070837981976838129960042023842577852825171543518879574482444653980732812339546698337358931961570975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH1)) = N3.frac (1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P02AtanDown ^ 2)) * q11EdgeS004G036082P02AtanH1)) = q11EdgeS004G036082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P02AtanDown ^ 2) 0 5 q11EdgeS004G036082P02AtanH1 q11EdgeS004G036082P02AtanH0 q11EdgeS004G036082P02AtanH1_exact hBridge33
theorem q11EdgeS004G036082P02AtanP0_exact : (q11EdgeS004G036082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6457562128ff086 : q11EdgeS004G036082P02AtanP1 = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanP1_exact : (q11EdgeS004G036082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P02AtanP1 = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f6457562128ff086
  have hBridge2 : q11EdgeS004G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge10 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (207620917433354536225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P02AtanP0 * (q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207620917433354536225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (207620917433354536225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P02AtanP0 * (q11EdgeS004G036082P02AtanDown ^ 2)) = q11EdgeS004G036082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02AtanDown ^ 2) 0 q11EdgeS004G036082P02AtanP0 q11EdgeS004G036082P02AtanP1 q11EdgeS004G036082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36fd8c4effa1eefc : q11EdgeS004G036082P02AtanP2 = N3.frac (43106445355867821582084590716784837250625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanP2_exact : (q11EdgeS004G036082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P02AtanP2 = N3.frac (43106445355867821582084590716784837250625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_36fd8c4effa1eefc
  have hBridge2 : q11EdgeS004G036082P02AtanP1 = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f6457562128ff086
  have hBridge3 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge10 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207620917433354536225 : Int) * (207620917433354536225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (43106445355867821582084590716784837250625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P02AtanP1 * (q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (43106445355867821582084590716784837250625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43106445355867821582084590716784837250625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (43106445355867821582084590716784837250625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P02AtanP1 * (q11EdgeS004G036082P02AtanDown ^ 2)) = q11EdgeS004G036082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02AtanDown ^ 2) 1 q11EdgeS004G036082P02AtanP1 q11EdgeS004G036082P02AtanP2 q11EdgeS004G036082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9fd304169db0353d : q11EdgeS004G036082P02AtanP3 = N3.frac (8949799732076042083165198400293868780461754792981700966390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanP3_exact : (q11EdgeS004G036082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P02AtanP3 = N3.frac (8949799732076042083165198400293868780461754792981700966390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9fd304169db0353d
  have hBridge2 : q11EdgeS004G036082P02AtanP2 = N3.frac (43106445355867821582084590716784837250625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_36fd8c4effa1eefc
  have hBridge3 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge10 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43106445355867821582084590716784837250625 : Int) * (207620917433354536225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (8949799732076042083165198400293868780461754792981700966390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P02AtanP2 * (q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (8949799732076042083165198400293868780461754792981700966390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8949799732076042083165198400293868780461754792981700966390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (8949799732076042083165198400293868780461754792981700966390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P02AtanP2 * (q11EdgeS004G036082P02AtanDown ^ 2)) = q11EdgeS004G036082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02AtanDown ^ 2) 2 q11EdgeS004G036082P02AtanP2 q11EdgeS004G036082P02AtanP3 q11EdgeS004G036082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_226bf97a6ea2d278 : q11EdgeS004G036082P02AtanP4 = N3.frac (1858165631218418483237791227739583538496602622616016008524063649904968609062890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanP4_exact : (q11EdgeS004G036082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P02AtanP4 = N3.frac (1858165631218418483237791227739583538496602622616016008524063649904968609062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_226bf97a6ea2d278
  have hBridge2 : q11EdgeS004G036082P02AtanP3 = N3.frac (8949799732076042083165198400293868780461754792981700966390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9fd304169db0353d
  have hBridge3 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge10 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8949799732076042083165198400293868780461754792981700966390625 : Int) * (207620917433354536225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1858165631218418483237791227739583538496602622616016008524063649904968609062890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P02AtanP3 * (q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (1858165631218418483237791227739583538496602622616016008524063649904968609062890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1858165631218418483237791227739583538496602622616016008524063649904968609062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1858165631218418483237791227739583538496602622616016008524063649904968609062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P02AtanP3 * (q11EdgeS004G036082P02AtanDown ^ 2)) = q11EdgeS004G036082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02AtanDown ^ 2) 3 q11EdgeS004G036082P02AtanP3 q11EdgeS004G036082P02AtanP4 q11EdgeS004G036082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2dc35806669d2086 : q11EdgeS004G036082P02AtanP5 = N3.frac (385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanP5_exact : (q11EdgeS004G036082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P02AtanP5 = N3.frac (385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2dc35806669d2086
  have hBridge2 : q11EdgeS004G036082P02AtanP4 = N3.frac (1858165631218418483237791227739583538496602622616016008524063649904968609062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_226bf97a6ea2d278
  have hBridge3 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge10 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1858165631218418483237791227739583538496602622616016008524063649904968609062890625 : Int) * (207620917433354536225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P02AtanP4 * (q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P02AtanP4 * (q11EdgeS004G036082P02AtanDown ^ 2)) = q11EdgeS004G036082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02AtanDown ^ 2) 4 q11EdgeS004G036082P02AtanP4 q11EdgeS004G036082P02AtanP5 q11EdgeS004G036082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_de42144d1746aac7 : q11EdgeS004G036082P02AtanP6 = N3.frac (80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanP6_exact : (q11EdgeS004G036082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P02AtanP6 = N3.frac (80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_de42144d1746aac7
  have hBridge2 : q11EdgeS004G036082P02AtanP5 = N3.frac (385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2dc35806669d2086
  have hBridge3 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14409056785 : Int) * (14409056785 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (207620917433354536225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P02AtanDown ^ 2) = (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanDown) := pow_two q11EdgeS004G036082P02AtanDown
  have hBridge10 : (q11EdgeS004G036082P02AtanDown ^ 2) = N3.frac (207620917433354536225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385794053096696378125471467239329125351230017291981845838328225190757795226800299136835423654775390625 : Int) * (207620917433354536225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P02AtanP5 * (q11EdgeS004G036082P02AtanDown ^ 2)) = N3.frac (80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P02AtanP5 * (q11EdgeS004G036082P02AtanDown ^ 2)) = q11EdgeS004G036082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P02AtanDown ^ 2) 5 q11EdgeS004G036082P02AtanP5 q11EdgeS004G036082P02AtanP6 q11EdgeS004G036082P02AtanP5_exact hBridge19
def q11EdgeS004G036082P02AtanSeries : QI := ⟨((24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715 : Rat) / (9009 * 2 ^ 494)), ((24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G036082P02AtanShifted : QI := ⟨((152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G036082P02AtanPositive : QI := ⟨((192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G036082P02AtanValue : QI := ⟨((480994176137 : Rat) / 549755813888), ((240497088069 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bbdd36e6917460e1 : q11EdgeS004G036082P02AtanSeries.lo = N3.frac (24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb5b92683f269379 : q11EdgeS004G036082P02AtanSeries.hi = N3.frac (24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanSeries_exact : atser q11EdgeS004G036082P02AtanRatio = q11EdgeS004G036082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P02AtanRatio q11EdgeS004G036082P02AtanDown q11EdgeS004G036082P02AtanUp q11EdgeS004G036082P02AtanH0 q11EdgeS004G036082P02AtanP6 q11EdgeS004G036082P02AtanSeries
    q11EdgeS004G036082P02AtanDown_exact q11EdgeS004G036082P02AtanUp_exact q11EdgeS004G036082P02AtanH0_exact q11EdgeS004G036082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P02AtanDown = N3.frac (14409056785) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G036082P02AtanUp = N3.frac (57636227141) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P02AtanH0 = N3.frac (1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_49a5ebc095ef5234
  have hBridge7 : q11EdgeS004G036082P02AtanP6 = N3.frac (80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_de42144d1746aac7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14409056785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14409056785 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (14409056785 : Int) * (1705038811507591960810997942360632142972474183309456805980338914552513249745528280626147594825156210355078142868592993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (24568001055641804021935164003992505496586619199252462344875431013332426280048203795365576049626847981501725973705899229190107505 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanH0) = N3.frac (24568001055641804021935164003992505496586619199252462344875431013332426280048203795365576049626847981501725973705899229190107505) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14409056785 : Int) * (80098915244268394655071011107765894015200077464804301957171863075475807726754707589477641460422540862662287035840087890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1154149818171565444365708687259164521351309569326764025813176013058775654428550345422853804291098721384083780177389156595406494140625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanP6) = N3.frac (1154149818171565444365708687259164521351309569326764025813176013058775654428550345422853804291098721384083780177389156595406494140625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1154149818171565444365708687259164521351309569326764025813176013058775654428550345422853804291098721384083780177389156595406494140625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1154149818171565444365708687259164521351309569326764025813176013058775654428550345422853804291098721384083780177389156595406494140625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanP6) / (13 : Rat)) = N3.frac (1154149818171565444365708687259164521351309569326764025813176013058775654428550345422853804291098721384083780177389156595406494140625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((24568001055641804021935164003992505496586619199252462344875431013332426280048203795365576049626847981501725973705899229190107505 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1154149818171565444365708687259164521351309569326764025813176013058775654428550345422853804291098721384083780177389156595406494140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanH0) - ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanP6) / (13 : Rat))) = N3.frac (24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((24568001055641804021935164003992505496586619199252462344875431013332426280048203795365576049626847981501725973705899229190107505 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1154149818171565444365708687259164521351309569326764025813176013058775654428550345422853804291098721384083780177389156595406494140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (24131973785143935502403672947955340007898099624650892095044639875069238236617811707718688638255131009918467561011795448848666083691897708113247624256965 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanH0) + ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanP6) / (13 : Rat))) = N3.frac (24131973785143935502403672947955340007898099624650892095044639875069238236617811707718688638255131009918467561011795448848666083691897708113247624256965) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57636227141 : Int) * 274877906944 - (14409056785 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G036082P02AtanUp - q11EdgeS004G036082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((24131973785143935502403672947955340007898099624650892095044639875069238236617811707718688638255131009918467561011795448848666083691897708113247624256965 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanH0) + ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P02AtanUp - q11EdgeS004G036082P02AtanDown)) = N3.frac (24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082P02AtanSeries.lo = N3.frac (24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbdd36e6917460e1
  have hBridge52 : q11EdgeS004G036082P02AtanSeries.hi = N3.frac (24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cb5b92683f269379
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanH0) - ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanP6) / (13 : Rat))) = q11EdgeS004G036082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanH0) + ((q11EdgeS004G036082P02AtanDown * q11EdgeS004G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P02AtanUp - q11EdgeS004G036082P02AtanDown)) = q11EdgeS004G036082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a6781f52e0215cc1 : q11EdgeS004G036082P02AtanShifted.lo = N3.frac (152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_640f474b7dd71069 : q11EdgeS004G036082P02AtanShifted.hi = N3.frac (152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanShifted_exact : atanS q11EdgeS004G036082P02AtanReduced = q11EdgeS004G036082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P02AtanReduced q11EdgeS004G036082P02AtanRatio q11EdgeS004G036082P02AtanIndex q11EdgeS004G036082P02AtanSeries q11EdgeS004G036082P02AtanShifted
    q11EdgeS004G036082P02AtanIndex_exact q11EdgeS004G036082P02AtanRatio_exact q11EdgeS004G036082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P02AtanSeries.lo = N3.frac (24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbdd36e6917460e1
  have hBridge9 : q11EdgeS004G036082P02AtanSeries.hi = N3.frac (24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cb5b92683f269379
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (24131973785143933902752024962165634117025859083448865502129576788174298459555857608255631600284352253843094813548967610508546757830526666879846745350715 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G036082P02AtanSeries.lo) = N3.frac (152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (24131973785563013266703136786480706931754933727050377216224290972994098729700587985901959159294852941174806502588557660506320611500103354581867748154821 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G036082P02AtanSeries.hi) = N3.frac (152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P02AtanShifted.lo = N3.frac (152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6781f52e0215cc1
  have hBridge21 : q11EdgeS004G036082P02AtanShifted.hi = N3.frac (152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_640f474b7dd71069
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G036082P02AtanSeries.lo) = q11EdgeS004G036082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G036082P02AtanSeries.hi) = q11EdgeS004G036082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d7203aab53a0893d : q11EdgeS004G036082P02AtanPositive.lo = N3.frac (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a0efb00de4e4a2c : q11EdgeS004G036082P02AtanPositive.hi = N3.frac (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P02AtanPositive_exact : atanP q11EdgeS004G036082P02AtanMagnitude = q11EdgeS004G036082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P02AtanMagnitude q11EdgeS004G036082P02AtanReduced q11EdgeS004G036082P02AtanShifted q11EdgeS004G036082P02AtanPositive
    q11EdgeS004G036082P02AtanReduced_exact q11EdgeS004G036082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P02AtanMagnitude = N3.frac (7945268593434359) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (1 : Int) * 6636348437500000 < (7945268593434359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1308920155934358 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082P02AtanShifted.lo = N3.frac (152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6781f52e0215cc1
  have hBridge24 : q11EdgeS004G036082P02AtanShifted.hi = N3.frac (152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_640f474b7dd71069
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (152895439922060814458670481317681786847100784681176688907289464374397667496171302942785100527319067342269591286720051347705059460138517667194653208100431775125236425609 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082P02AtanShifted.hi) = N3.frac (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (152895439921860981845482742565743585343275525448884986052176453997547381459607506272761427997647862082006409597634256110941478834096642657265626675601798915641745267831 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082P02AtanShifted.lo) = N3.frac (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082P02AtanPositive.lo = N3.frac (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d7203aab53a0893d
  have hBridge46 : q11EdgeS004G036082P02AtanPositive.hi = N3.frac (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a0efb00de4e4a2c
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082P02AtanShifted.hi) = q11EdgeS004G036082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082P02AtanShifted.lo) = q11EdgeS004G036082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082P02AtanValue_exact : atanI q11EdgeS004G036082P02AtanArgument = q11EdgeS004G036082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P02AtanArgument q11EdgeS004G036082P02AtanMagnitude q11EdgeS004G036082P02AtanPositive q11EdgeS004G036082P02AtanValue
    q11EdgeS004G036082P02AtanMagnitude_exact q11EdgeS004G036082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P02AtanArgument = N3.frac (7945268593434359) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (0 : Int) * 6636348437500000 ≤ (7945268593434359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7945268593434359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P02AtanPositive.lo = N3.frac (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d7203aab53a0893d
  have hBridge10 : q11EdgeS004G036082P02AtanPositive.hi = N3.frac (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a0efb00de4e4a2c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (961988352274 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182393489777294496056658041305138048575403777191689068113214751083134245956079725904734922417195673636184622694945041037328669078017953409498510218475036313280741113856 rfl
  have hInt13 : (192235912300806449841511512939669946255242190666043114394518510301982149545355456511951101648594495305530210927155199087322856009563548745479293589428653863151771507831 : Int) * 1099511627776 < ((961988352274 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37323953111742800916129532469913789303417478021347846715614507114248363380070809030138809477327757365212883730623336038179852897721954108660616309524963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P02AtanPositive.lo) = N3.frac (961988352274) 1099511627776 := root129_rdn_cert (961988352274 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((961988352276 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182394329904949014920605650659511991947169508687480943947791400198330817413239439991549591450537727284203300163323486279359803529892858172532430002244085240030480564223 rfl
  have hInt17 : (192235912301006282455797838906053334243931387767210076439025626954897620156063399472961687224946453240467761275713611479093424167733265640785862731805986260226058298249 : Int) * 1099511627776 ≤ (961988352276 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37323112984088282052181923115539845931651746525555970881037857999051791922911094943324140443985703717194206262244890796148718445847049345626696525755914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G036082P02AtanPositive.hi) = N3.frac (961988352276) 1099511627776 := root129_rup_cert (961988352276 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P02AtanValue.lo = N3.frac (480994176137) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G036082P02AtanValue.hi = N3.frac (240497088069) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (961988352274 : Int) * 549755813888 = (480994176137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P02AtanPositive.lo) = q11EdgeS004G036082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (961988352276 : Int) * 274877906944 = (240497088069 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P02AtanPositive.hi) = q11EdgeS004G036082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P02 : EV := ⟨⟨((256394759941 : Rat) / 1099511627776), ((256394759947 : Rat) / 1099511627776)⟩, ⟨((506714426077 : Rat) / 1099511627776), ((506714426079 : Rat) / 1099511627776)⟩, ⟨((480994176137 : Rat) / 549755813888), ((240497088069 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G036082P02AtU_exact : edge q11EdgeS004G036082P02U q11EdgeS004G036082Y = q11EdgeS004G036082P02 := by
  refine q11Edge082_exact q11EdgeS004G036082P02U q11EdgeS004G036082Y q11EdgeS004G036082P02LogArgument q11EdgeS004G036082P02AtanArgument q11EdgeS004G036082P02LogValue q11EdgeS004G036082P02AtanValue q11EdgeS004G036082P02
    q11EdgeS004G036082P02LogArgument_exact q11EdgeS004G036082P02AtanArgument_exact q11EdgeS004G036082P02LogValue_exact q11EdgeS004G036082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P02U = N3.frac (7945268593434359) (6529606572111250) := rfl
  have hBridge5 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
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
  have hInt17 : 0 < (6529606572111250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6529606572111249 rfl
  have hInt18 : (0 : Int) * 6529606572111250 ≤ (7945268593434359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7945268593434359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P02LogValue.lo = N3.frac (506714426077) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G036082P02LogValue.hi = N3.frac (506714426079) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (506714426077 : Int) * (1099511627776 : Int) = (506714426077 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.lo) = N3.frac (506714426077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (506714426079 : Int) * (1099511627776 : Int) = (506714426079 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.hi) = N3.frac (506714426079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P02AtanValue.lo = N3.frac (480994176137) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G036082P02AtanValue.hi = N3.frac (240497088069) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((506714426077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-592797201699 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.lo) - (1 : Rat)) = N3.frac (-592797201699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7945268593434359 : Int) * (-592797201699 : Int) * (7179378350838908012462080000 : Int) = (-4709932988934837739239775941 : Int) * 6529606572111250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.lo) - (1 : Rat))) = N3.frac (-4709932988934837739239775941) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (480994176137 : Int) * (179484458770972700311552 : Int) = (159602247462668986796875 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P02AtanValue.lo) = N3.frac (159602247462668986796875) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4709932988934837739239775941 : Int) * 179484458770972700311552 + (159602247462668986796875 : Int) * 7179378350838908012462080000) * (7179378350838908012462080000 : Int) = (1674156909571921732635224059 : Int) * 7179378350838908012462080000 * 179484458770972700311552 := rfl
  have hBridge57 : ((q11EdgeS004G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P02AtanValue.lo)) = N3.frac (1674156909571921732635224059) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((506714426079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-592797201697 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.hi) - (1 : Rat)) = N3.frac (-592797201697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7945268593434359 : Int) * (-592797201697 : Int) * (7179378350838908012462080000 : Int) = (-4709932988918947202052907223 : Int) * 6529606572111250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.hi) - (1 : Rat))) = N3.frac (-4709932988918947202052907223) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (240497088069 : Int) * (89742229385486350155776 : Int) = (79801123731500402109375 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P02AtanValue.hi) = N3.frac (79801123731500402109375) (89742229385486350155776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4709932988918947202052907223 : Int) * 89742229385486350155776 + (79801123731500402109375 : Int) * 7179378350838908012462080000) * (7179378350838908012462080000 : Int) = (1674156909601084966697092777 : Int) * 7179378350838908012462080000 * 89742229385486350155776 := rfl
  have hBridge77 : ((q11EdgeS004G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P02AtanValue.hi)) = N3.frac (1674156909601084966697092777) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7179378350838908012462080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (256394759941 : Int) * 7179378350838908012462080000 ≤ (1674156909571921732635224059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6907003776429029180030582784 rfl
  have hInt80 : (1674156909571921732635224059 : Int) * 1099511627776 < ((256394759941 : Int)+1) * 7179378350838908012462080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272374574409878832431497215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P02AtanValue.lo))) = N3.frac (256394759941) 1099511627776 := root129_rdn_cert (256394759941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7179378350838908012462080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((256394759947 : Int)-1) * 7179378350838908012462080000 < (1674156909601084966697092777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3075426976812251538314493951 rfl
  have hInt84 : (1674156909601084966697092777 : Int) * 1099511627776 ≤ (256394759947 : Int) * 7179378350838908012462080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4103951374026656474147586048 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P02AtanValue.hi))) = N3.frac (256394759947) 1099511627776 := root129_rup_cert (256394759947 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P02.g.lo = N3.frac (256394759941) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (256394759941 : Int) * 1099511627776 = (256394759941 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P02AtanValue.lo))) = q11EdgeS004G036082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P02.g.hi = N3.frac (256394759947) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (256394759947 : Int) * 1099511627776 = (256394759947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P02AtanValue.hi))) = q11EdgeS004G036082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P02.l.lo = N3.frac (506714426077) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (506714426077 : Int) * 1099511627776 = (506714426077 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.lo) = q11EdgeS004G036082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P02.l.hi = N3.frac (506714426079) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (506714426079 : Int) * 1099511627776 = (506714426079 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P02LogValue.hi) = q11EdgeS004G036082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P02.a.lo = N3.frac (480994176137) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (480994176137 : Int) * 549755813888 = (480994176137 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G036082P02AtanValue.lo = q11EdgeS004G036082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P02.a.hi = N3.frac (240497088069) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (240497088069 : Int) * 274877906944 = (240497088069 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G036082P02AtanValue.hi = q11EdgeS004G036082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P02_exact : edge (q11EdgeS004G036082X - pinnedEdge 2) q11EdgeS004G036082Y = q11EdgeS004G036082P02 := by
  rw [q11EdgeS004G036082P02U_exact]
  exact q11EdgeS004G036082P02AtU_exact

end Li2Lean.P0.Q11Data
end
