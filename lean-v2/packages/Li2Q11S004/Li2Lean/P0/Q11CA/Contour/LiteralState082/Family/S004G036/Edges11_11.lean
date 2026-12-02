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
def q11EdgeS004G036082F02U : Rat := ((27534088309768109 : Rat) / 6529606572111250)
def q11EdgeS004G036082F02LogArgument : Rat := ((802167139634017532961715353435881 : Rat) / 42635761986558428646282376562500)
def q11EdgeS004G036082F02AtanArgument : Rat := ((27534088309768109 : Rat) / 6636348437500000)
theorem q11EdgeS004G036082F02U_exact : q11EdgeS004G036082X + frequencyEdge 2 = q11EdgeS004G036082F02U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 2 + (5 : Int) * 3264803286055625) * (6529606572111250 : Int) = (27534088309768109 : Int) * 3264803286055625 * 2 := rfl
  have hBridge7 : (q11EdgeS004G036082X + frequencyEdge 2) = N3.frac (27534088309768109) (6529606572111250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082F02U = N3.frac (27534088309768109) (6529606572111250) := rfl
  have hInt9 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27534088309768109 : Int) * 6529606572111250 = (27534088309768109 : Int) * 6529606572111250 := rfl
  have hBridge12 : (q11EdgeS004G036082X + frequencyEdge 2) = q11EdgeS004G036082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082F02LogArgument_exact : q11EdgeS004G036082F02U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082F02LogArgument := by
  have hBridge1 : q11EdgeS004G036082F02U = N3.frac (27534088309768109) (6529606572111250) := rfl
  have hInt2 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27534088309768109 : Int) * (27534088309768109 : Int) * (42635761986558428646282376562500 : Int) = (758126019050108841555465353435881 : Int) * 6529606572111250 * 6529606572111250 := rfl
  have hBridge6 : (q11EdgeS004G036082F02U * q11EdgeS004G036082F02U) = N3.frac (758126019050108841555465353435881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02U ^ 2) = (q11EdgeS004G036082F02U * q11EdgeS004G036082F02U) := pow_two q11EdgeS004G036082F02U
  have hBridge8 : (q11EdgeS004G036082F02U ^ 2) = N3.frac (758126019050108841555465353435881) (42635761986558428646282376562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((758126019050108841555465353435881 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 42635761986558428646282376562500) * (42635761986558428646282376562500 : Int) = (802167139634017532961715353435881 : Int) * 42635761986558428646282376562500 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082F02U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (802167139634017532961715353435881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082F02LogArgument = N3.frac (802167139634017532961715353435881) (42635761986558428646282376562500) := rfl
  have hInt23 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (802167139634017532961715353435881 : Int) * 42635761986558428646282376562500 = (802167139634017532961715353435881 : Int) * 42635761986558428646282376562500 := rfl
  have hBridge26 : ((q11EdgeS004G036082F02U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082F02AtanArgument_exact : q11EdgeS004G036082F02U / q11EdgeS004G036082Y = q11EdgeS004G036082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G036082F02U = N3.frac (27534088309768109) (6529606572111250) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27534088309768109 : Int) * 5223685257689 * (6636348437500000 : Int) = (27534088309768109 : Int) * 6529606572111250 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082F02U / q11EdgeS004G036082Y) = N3.frac (27534088309768109) (6636348437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082F02AtanArgument = N3.frac (27534088309768109) (6636348437500000) := rfl
  have hInt10 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27534088309768109 : Int) * 6636348437500000 = (27534088309768109 : Int) * 6636348437500000 := rfl
  have hBridge13 : (q11EdgeS004G036082F02U / q11EdgeS004G036082Y) = q11EdgeS004G036082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082F02LogK : Int := 4
def q11EdgeS004G036082F02LogDown : Rat := ((1292917108127 : Rat) / 1099511627776)
def q11EdgeS004G036082F02LogUp : Rat := ((40403659629 : Rat) / 34359738368)
def q11EdgeS004G036082F02LogY : Rat := ((193405480351 : Rat) / 2392428735903)
theorem q11EdgeS004G036082F02LogK_exact : logRed q11EdgeS004G036082F02LogArgument = q11EdgeS004G036082F02LogK := by
  have hBridge1 : q11EdgeS004G036082F02LogArgument = N3.frac (802167139634017532961715353435881) (42635761986558428646282376562500) := rfl
  have hInt2 : (42635761986558428646282376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14010783568271032530729368589021 : Int) * 802167139634017532961715353435881 + (-263604768751043550785235923523833 : Int) * 42635761986558428646282376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082F02LogArgument.num = (802167139634017532961715353435881 : Int) ∧ q11EdgeS004G036082F02LogArgument.den = (42635761986558428646282376562500 : Nat) := N3.canonical hInt2 (14010783568271032530729368589021) (-263604768751043550785235923523833) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 802167139634017532961715353435881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (802167139634017532961715353435881 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 802167139634017532961715353435881 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 105 ≤ 42635761986558428646282376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42635761986558428646282376562500 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42635761986558428646282376562500 = 105 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (802167139634017532961715353435881 : Int) * 1 * (682172191784934858340518025000000 : Int) = (802167139634017532961715353435881 : Int) * 42635761986558428646282376562500 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082F02LogArgument / pow2z (4 : Int)) = N3.frac (802167139634017532961715353435881) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (682172191784934858340518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682172191784934858340518024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (802167139634017532961715353435881 : Int) * 3 ≤ (4 : Int) * 682172191784934858340518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322187348237686834476926039692357 rfl
  have hBridge42 : (q11EdgeS004G036082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (682172191784934858340518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682172191784934858340518024999999 rfl
  have hInt45 : (2 : Int) * 682172191784934858340518025000000 ≤ (802167139634017532961715353435881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1042157035332182882204110010307643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G036082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 105 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G036082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 802167139634017532961715353435881 : Int) - (Nat.log2 42635761986558428646282376562500 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G036082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G036082F02LogDown_exact : rdn (q11EdgeS004G036082F02LogArgument / pow2z q11EdgeS004G036082F02LogK) = q11EdgeS004G036082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogArgument = N3.frac (802167139634017532961715353435881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (802167139634017532961715353435881 : Int) * 1 * (682172191784934858340518025000000 : Int) = (802167139634017532961715353435881 : Int) * 42635761986558428646282376562500 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F02LogArgument / pow2z q11EdgeS004G036082F02LogK) = N3.frac (802167139634017532961715353435881) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (682172191784934858340518025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1292917108127 : Int) * 682172191784934858340518025000000 ≤ (802167139634017532961715353435881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181299198560411431339183579630656 rfl
  have hInt18 : (802167139634017532961715353435881 : Int) * 1099511627776 < ((1292917108127 : Int)+1) * 682172191784934858340518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500872993224523427001334445369343 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082F02LogArgument / pow2z q11EdgeS004G036082F02LogK)) = N3.frac (1292917108127) 1099511627776 := root129_rdn_cert (1292917108127 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F02LogDown = N3.frac (1292917108127) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1292917108127 : Int) * 1099511627776 = (1292917108127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082F02LogArgument / pow2z q11EdgeS004G036082F02LogK)) = q11EdgeS004G036082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F02LogUp_exact : rup (q11EdgeS004G036082F02LogArgument / pow2z q11EdgeS004G036082F02LogK) = q11EdgeS004G036082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogArgument = N3.frac (802167139634017532961715353435881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (802167139634017532961715353435881 : Int) * 1 * (682172191784934858340518025000000 : Int) = (802167139634017532961715353435881 : Int) * 42635761986558428646282376562500 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F02LogArgument / pow2z q11EdgeS004G036082F02LogK) = N3.frac (802167139634017532961715353435881) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (682172191784934858340518025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1292917108128 : Int)-1) * 682172191784934858340518025000000 < (802167139634017532961715353435881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181299198560411431339183579630655 rfl
  have hInt18 : (802167139634017532961715353435881 : Int) * 1099511627776 ≤ (1292917108128 : Int) * 682172191784934858340518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500872993224523427001334445369344 rfl
  have hBridge19 : (rup (q11EdgeS004G036082F02LogArgument / pow2z q11EdgeS004G036082F02LogK)) = N3.frac (1292917108128) 1099511627776 := root129_rup_cert (1292917108128 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F02LogUp = N3.frac (40403659629) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1292917108128 : Int) * 34359738368 = (40403659629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082F02LogArgument / pow2z q11EdgeS004G036082F02LogK)) = q11EdgeS004G036082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F02LogY_exact : logCoordinate q11EdgeS004G036082F02LogDown = q11EdgeS004G036082F02LogY := by
  have hBridge1 : q11EdgeS004G036082F02LogDown = N3.frac (1292917108127) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1292917108127 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (193405480351 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082F02LogDown - (1 : Rat)) = N3.frac (193405480351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1292917108127 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2392428735903 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082F02LogDown + (1 : Rat)) = N3.frac (2392428735903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193405480351 : Int) * 1099511627776 * (2392428735903 : Int) = (193405480351 : Int) * 1099511627776 * (2392428735903 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082F02LogDown - (1 : Rat)) / (q11EdgeS004G036082F02LogDown + (1 : Rat))) = N3.frac (193405480351) (2392428735903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082F02LogDown = ((q11EdgeS004G036082F02LogDown - (1 : Rat)) / (q11EdgeS004G036082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082F02LogDown = N3.frac (193405480351) (2392428735903) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt23 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193405480351 : Int) * 2392428735903 = (193405480351 : Int) * 2392428735903 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082F02LogDown = q11EdgeS004G036082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082F02LogH0 : Rat := ((790093219795421334241912791665038473411502254902794470434680123568243995729814773094241459434779945312961812159272539265649156 : Rat) / 788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955)
def q11EdgeS004G036082F02LogH1 : Rat := ((46093305436648076262971476153919308974014213223852642917487713783879320419535873021369262969956023001 : Rat) / 137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995)
def q11EdgeS004G036082F02LogH2 : Rat := ((4835444639995702346983096050175938013059139384808086146516097859123200431136 : Rat) / 24064316769502603972475993818342972226839104303966465094593942809826173592555)
def q11EdgeS004G036082F02LogH3 : Rat := ((120737204605975784950784407154838112314831516062525 : Rat) / 840863519292036422739427584459293487847471338576879)
def q11EdgeS004G036082F02LogH4 : Rat := ((2344352553280996339156604 : Rat) / 20986955940039563911159833)
def q11EdgeS004G036082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F02LogP1 : Rat := ((37405679829801047083201 : Rat) / 5723715256374426521225409)
def q11EdgeS004G036082F02LogP2 : Rat := ((1399184883529584890685983537334762829816406401 : Rat) / 32760916336053367119717957836076369656394987217281)
def q11EdgeS004G036082F02LogP3 : Rat := ((52337461776005120840086169257983333948358428737477730530856675969601 : Rat) / 187514156645474836149163588194880303066278734836102325412420333583061092929)
def q11EdgeS004G036082F02LogP4 : Rat := ((1957718338297698035906531487294217656531890949630406723357002979401528948491456269593772801 : Rat) / 1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961)
def q11EdgeS004G036082F02LogP5 : Rat := ((73229785359293826183464342166910280797032500835295864667579476827217100836013107211168218900201467036394137816001 : Rat) / 6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049)
def q11EdgeS004G036082F02LogP6 : Rat := ((2739209905154797097720541810394941234852478371882974942533703775112029400326806349663085287390433780881213275078599392953951813476099201 : Rat) / 35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041)
theorem q11EdgeS004G036082F02LogH6_exact : hsum (q11EdgeS004G036082F02LogY ^ 2) 6 0 = q11EdgeS004G036082F02LogH6 := by
  have hBridge1 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt2 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge6 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge8 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082F02LogH5_exact : hsum (q11EdgeS004G036082F02LogY ^ 2) 5 1 = q11EdgeS004G036082F02LogH5 := by
  have hBridge1 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt2 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge6 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge8 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37405679829801047083201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5723715256374426521225409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH6)) = q11EdgeS004G036082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 5 0 q11EdgeS004G036082F02LogH6 q11EdgeS004G036082F02LogH5 q11EdgeS004G036082F02LogH6_exact hBridge32
theorem q11EdgeS004G036082F02LogH4_exact : hsum (q11EdgeS004G036082F02LogY ^ 2) 4 2 = q11EdgeS004G036082F02LogH4 := by
  have hBridge1 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt2 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge6 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge8 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogH4 = N3.frac (2344352553280996339156604) (20986955940039563911159833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62960867820118691733479499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37405679829801047083201 : Int) * (1 : Int) * (62960867820118691733479499 : Int) = (37405679829801047083201 : Int) * 5723715256374426521225409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH5) = N3.frac (37405679829801047083201) (62960867820118691733479499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62960867820118691733479499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20986955940039563911159833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62960867820118691733479499 + (37405679829801047083201 : Int) * 9) * (20986955940039563911159833 : Int) = (2344352553280996339156604 : Int) * 9 * 62960867820118691733479499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH5)) = N3.frac (2344352553280996339156604) (20986955940039563911159833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20986955940039563911159833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20986955940039563911159833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2344352553280996339156604 : Int) * 20986955940039563911159833 = (2344352553280996339156604 : Int) * 20986955940039563911159833 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH5)) = q11EdgeS004G036082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 4 1 q11EdgeS004G036082F02LogH5 q11EdgeS004G036082F02LogH4 q11EdgeS004G036082F02LogH5_exact hBridge32
theorem q11EdgeS004G036082F02LogH3_exact : hsum (q11EdgeS004G036082F02LogY ^ 2) 3 3 = q11EdgeS004G036082F02LogH3 := by
  have hBridge1 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt2 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge6 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge8 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogH3 = N3.frac (120737204605975784950784407154838112314831516062525) (840863519292036422739427584459293487847471338576879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F02LogH4 = N3.frac (2344352553280996339156604) (20986955940039563911159833) := rfl
  have hInt19 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20986955940039563911159833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120123359898862346105632512065613355406781619796697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37405679829801047083201 : Int) * (2344352553280996339156604 : Int) * (120123359898862346105632512065613355406781619796697 : Int) = (87692101016205549307413584174965272578556609404 : Int) * 5723715256374426521225409 * 20986955940039563911159833 := rfl
  have hBridge23 : ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH4) = N3.frac (87692101016205549307413584174965272578556609404) (120123359898862346105632512065613355406781619796697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120123359898862346105632512065613355406781619796697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (840863519292036422739427584459293487847471338576879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120123359898862346105632512065613355406781619796697 + (87692101016205549307413584174965272578556609404 : Int) * 7) * (840863519292036422739427584459293487847471338576879 : Int) = (120737204605975784950784407154838112314831516062525 : Int) * 7 * 120123359898862346105632512065613355406781619796697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH4)) = N3.frac (120737204605975784950784407154838112314831516062525) (840863519292036422739427584459293487847471338576879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (840863519292036422739427584459293487847471338576879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (840863519292036422739427584459293487847471338576879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120737204605975784950784407154838112314831516062525 : Int) * 840863519292036422739427584459293487847471338576879 = (120737204605975784950784407154838112314831516062525 : Int) * 840863519292036422739427584459293487847471338576879 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH4)) = q11EdgeS004G036082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 3 2 q11EdgeS004G036082F02LogH4 q11EdgeS004G036082F02LogH3 q11EdgeS004G036082F02LogH4_exact hBridge32
theorem q11EdgeS004G036082F02LogH2_exact : hsum (q11EdgeS004G036082F02LogY ^ 2) 2 4 = q11EdgeS004G036082F02LogH2 := by
  have hBridge1 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt2 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge6 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge8 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogH2 = N3.frac (4835444639995702346983096050175938013059139384808086146516097859123200431136) (24064316769502603972475993818342972226839104303966465094593942809826173592555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F02LogH3 = N3.frac (120737204605975784950784407154838112314831516062525) (840863519292036422739427584459293487847471338576879) := rfl
  have hInt19 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (840863519292036422739427584459293487847471338576879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4812863353900520794495198763668594445367820860793293018918788561965234718511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37405679829801047083201 : Int) * (120737204605975784950784407154838112314831516062525 : Int) * (4812863353900520794495198763668594445367820860793293018918788561965234718511 : Int) = (4516257219036310497579457301468713538263704802958625519461859431593142525 : Int) * 5723715256374426521225409 * 840863519292036422739427584459293487847471338576879 := rfl
  have hBridge23 : ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH3) = N3.frac (4516257219036310497579457301468713538263704802958625519461859431593142525) (4812863353900520794495198763668594445367820860793293018918788561965234718511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4812863353900520794495198763668594445367820860793293018918788561965234718511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24064316769502603972475993818342972226839104303966465094593942809826173592555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4812863353900520794495198763668594445367820860793293018918788561965234718511 + (4516257219036310497579457301468713538263704802958625519461859431593142525 : Int) * 5) * (24064316769502603972475993818342972226839104303966465094593942809826173592555 : Int) = (4835444639995702346983096050175938013059139384808086146516097859123200431136 : Int) * 5 * 4812863353900520794495198763668594445367820860793293018918788561965234718511 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH3)) = N3.frac (4835444639995702346983096050175938013059139384808086146516097859123200431136) (24064316769502603972475993818342972226839104303966465094593942809826173592555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24064316769502603972475993818342972226839104303966465094593942809826173592555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24064316769502603972475993818342972226839104303966465094593942809826173592555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4835444639995702346983096050175938013059139384808086146516097859123200431136 : Int) * 24064316769502603972475993818342972226839104303966465094593942809826173592555 = (4835444639995702346983096050175938013059139384808086146516097859123200431136 : Int) * 24064316769502603972475993818342972226839104303966465094593942809826173592555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH3)) = q11EdgeS004G036082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 2 3 q11EdgeS004G036082F02LogH3 q11EdgeS004G036082F02LogH2 q11EdgeS004G036082F02LogH3_exact hBridge32
theorem q11EdgeS004G036082F02LogH1_exact : hsum (q11EdgeS004G036082F02LogY ^ 2) 1 5 = q11EdgeS004G036082F02LogH1 := by
  have hBridge1 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt2 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge6 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge8 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogH1 = N3.frac (46093305436648076262971476153919308974014213223852642917487713783879320419535873021369262969956023001) (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F02LogH2 = N3.frac (4835444639995702346983096050175938013059139384808086146516097859123200431136) (24064316769502603972475993818342972226839104303966465094593942809826173592555) := rfl
  have hInt19 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24064316769502603972475993818342972226839104303966465094593942809826173592555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37405679829801047083201 : Int) * (4835444639995702346983096050175938013059139384808086146516097859123200431136 : Int) * (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 : Int) = (180873094038406828752082021798261855549286447758650500058147359251620638110910899068413598462946336 : Int) * 5723715256374426521225409 * 24064316769502603972475993818342972226839104303966465094593942809826173592555 := rfl
  have hBridge23 : ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH2) = N3.frac (180873094038406828752082021798261855549286447758650500058147359251620638110910899068413598462946336) (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 + (180873094038406828752082021798261855549286447758650500058147359251620638110910899068413598462946336 : Int) * 3) * (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 : Int) = (46093305436648076262971476153919308974014213223852642917487713783879320419535873021369262969956023001 : Int) * 3 * 137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH2)) = N3.frac (46093305436648076262971476153919308974014213223852642917487713783879320419535873021369262969956023001) (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46093305436648076262971476153919308974014213223852642917487713783879320419535873021369262969956023001 : Int) * 137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 = (46093305436648076262971476153919308974014213223852642917487713783879320419535873021369262969956023001 : Int) * 137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH2)) = q11EdgeS004G036082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 1 4 q11EdgeS004G036082F02LogH2 q11EdgeS004G036082F02LogH1 q11EdgeS004G036082F02LogH2_exact hBridge32
theorem q11EdgeS004G036082F02LogH0_exact : hsum (q11EdgeS004G036082F02LogY ^ 2) 0 6 = q11EdgeS004G036082F02LogH0 := by
  have hBridge1 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt2 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge6 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge8 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F02LogH0 = N3.frac (790093219795421334241912791665038473411502254902794470434680123568243995729814773094241459434779945312961812159272539265649156) (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F02LogH1 = N3.frac (46093305436648076262971476153919308974014213223852642917487713783879320419535873021369262969956023001) (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995) := rfl
  have hInt19 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37405679829801047083201 : Int) * (46093305436648076262971476153919308974014213223852642917487713783879320419535873021369262969956023001 : Int) * (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 : Int) = (1724151425460485891516605582353795100197060528924717456254293929329868485228591275533988816537833597830804157549193116706201 : Int) * 5723715256374426521225409 * 137737297027829008302658182396363141355394780328281977252288699273883099344274886366902548114479229995 := rfl
  have hBridge23 : ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH1) = N3.frac (1724151425460485891516605582353795100197060528924717456254293929329868485228591275533988816537833597830804157549193116706201) (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 + (1724151425460485891516605582353795100197060528924717456254293929329868485228591275533988816537833597830804157549193116706201 : Int) * 1) * (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 : Int) = (790093219795421334241912791665038473411502254902794470434680123568243995729814773094241459434779945312961812159272539265649156 : Int) * 1 * 788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH1)) = N3.frac (790093219795421334241912791665038473411502254902794470434680123568243995729814773094241459434779945312961812159272539265649156) (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (790093219795421334241912791665038473411502254902794470434680123568243995729814773094241459434779945312961812159272539265649156 : Int) * 788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 = (790093219795421334241912791665038473411502254902794470434680123568243995729814773094241459434779945312961812159272539265649156 : Int) * 788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F02LogY ^ 2) * q11EdgeS004G036082F02LogH1)) = q11EdgeS004G036082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 0 5 q11EdgeS004G036082F02LogH1 q11EdgeS004G036082F02LogH0 q11EdgeS004G036082F02LogH1_exact hBridge32
theorem q11EdgeS004G036082F02LogP0_exact : (q11EdgeS004G036082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F02LogP0 := by
  have hBridge1 : q11EdgeS004G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082F02LogP1_exact : (q11EdgeS004G036082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F02LogP1 := by
  have hBridge1 : q11EdgeS004G036082F02LogP1 = N3.frac (37405679829801047083201) (5723715256374426521225409) := rfl
  have hBridge2 : q11EdgeS004G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt4 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge8 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge10 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (37405679829801047083201 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 1 * 5723715256374426521225409 := rfl
  have hBridge15 : (q11EdgeS004G036082F02LogP0 * (q11EdgeS004G036082F02LogY ^ 2)) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37405679829801047083201 : Int) * 5723715256374426521225409 = (37405679829801047083201 : Int) * 5723715256374426521225409 := rfl
  have hBridge19 : (q11EdgeS004G036082F02LogP0 * (q11EdgeS004G036082F02LogY ^ 2)) = q11EdgeS004G036082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 0 q11EdgeS004G036082F02LogP0 q11EdgeS004G036082F02LogP1 q11EdgeS004G036082F02LogP0_exact hBridge19
theorem q11EdgeS004G036082F02LogP2_exact : (q11EdgeS004G036082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F02LogP2 := by
  have hBridge1 : q11EdgeS004G036082F02LogP2 = N3.frac (1399184883529584890685983537334762829816406401) (32760916336053367119717957836076369656394987217281) := rfl
  have hBridge2 : q11EdgeS004G036082F02LogP1 = N3.frac (37405679829801047083201) (5723715256374426521225409) := rfl
  have hBridge3 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt4 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge8 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge10 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge9.trans hBridge8
  have hInt11 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32760916336053367119717957836076369656394987217281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37405679829801047083201 : Int) * (37405679829801047083201 : Int) * (32760916336053367119717957836076369656394987217281 : Int) = (1399184883529584890685983537334762829816406401 : Int) * 5723715256374426521225409 * 5723715256374426521225409 := rfl
  have hBridge15 : (q11EdgeS004G036082F02LogP1 * (q11EdgeS004G036082F02LogY ^ 2)) = N3.frac (1399184883529584890685983537334762829816406401) (32760916336053367119717957836076369656394987217281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32760916336053367119717957836076369656394987217281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32760916336053367119717957836076369656394987217281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1399184883529584890685983537334762829816406401 : Int) * 32760916336053367119717957836076369656394987217281 = (1399184883529584890685983537334762829816406401 : Int) * 32760916336053367119717957836076369656394987217281 := rfl
  have hBridge19 : (q11EdgeS004G036082F02LogP1 * (q11EdgeS004G036082F02LogY ^ 2)) = q11EdgeS004G036082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 1 q11EdgeS004G036082F02LogP1 q11EdgeS004G036082F02LogP2 q11EdgeS004G036082F02LogP1_exact hBridge19
theorem q11EdgeS004G036082F02LogP3_exact : (q11EdgeS004G036082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F02LogP3 := by
  have hBridge1 : q11EdgeS004G036082F02LogP3 = N3.frac (52337461776005120840086169257983333948358428737477730530856675969601) (187514156645474836149163588194880303066278734836102325412420333583061092929) := rfl
  have hBridge2 : q11EdgeS004G036082F02LogP2 = N3.frac (1399184883529584890685983537334762829816406401) (32760916336053367119717957836076369656394987217281) := rfl
  have hBridge3 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt4 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge8 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge10 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge9.trans hBridge8
  have hInt11 : (32760916336053367119717957836076369656394987217281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187514156645474836149163588194880303066278734836102325412420333583061092929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1399184883529584890685983537334762829816406401 : Int) * (37405679829801047083201 : Int) * (187514156645474836149163588194880303066278734836102325412420333583061092929 : Int) = (52337461776005120840086169257983333948358428737477730530856675969601 : Int) * 32760916336053367119717957836076369656394987217281 * 5723715256374426521225409 := rfl
  have hBridge15 : (q11EdgeS004G036082F02LogP2 * (q11EdgeS004G036082F02LogY ^ 2)) = N3.frac (52337461776005120840086169257983333948358428737477730530856675969601) (187514156645474836149163588194880303066278734836102325412420333583061092929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187514156645474836149163588194880303066278734836102325412420333583061092929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187514156645474836149163588194880303066278734836102325412420333583061092929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52337461776005120840086169257983333948358428737477730530856675969601 : Int) * 187514156645474836149163588194880303066278734836102325412420333583061092929 = (52337461776005120840086169257983333948358428737477730530856675969601 : Int) * 187514156645474836149163588194880303066278734836102325412420333583061092929 := rfl
  have hBridge19 : (q11EdgeS004G036082F02LogP2 * (q11EdgeS004G036082F02LogY ^ 2)) = q11EdgeS004G036082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 2 q11EdgeS004G036082F02LogP2 q11EdgeS004G036082F02LogP3 q11EdgeS004G036082F02LogP2_exact hBridge19
theorem q11EdgeS004G036082F02LogP4_exact : (q11EdgeS004G036082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F02LogP4 := by
  have hBridge1 : q11EdgeS004G036082F02LogP4 = N3.frac (1957718338297698035906531487294217656531890949630406723357002979401528948491456269593772801) (1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961) := rfl
  have hBridge2 : q11EdgeS004G036082F02LogP3 = N3.frac (52337461776005120840086169257983333948358428737477730530856675969601) (187514156645474836149163588194880303066278734836102325412420333583061092929) := rfl
  have hBridge3 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt4 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge8 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge10 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge9.trans hBridge8
  have hInt11 : (187514156645474836149163588194880303066278734836102325412420333583061092929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52337461776005120840086169257983333948358428737477730530856675969601 : Int) * (37405679829801047083201 : Int) * (1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961 : Int) = (1957718338297698035906531487294217656531890949630406723357002979401528948491456269593772801 : Int) * 187514156645474836149163588194880303066278734836102325412420333583061092929 * 5723715256374426521225409 := rfl
  have hBridge15 : (q11EdgeS004G036082F02LogP3 * (q11EdgeS004G036082F02LogY ^ 2)) = N3.frac (1957718338297698035906531487294217656531890949630406723357002979401528948491456269593772801) (1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1957718338297698035906531487294217656531890949630406723357002979401528948491456269593772801 : Int) * 1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961 = (1957718338297698035906531487294217656531890949630406723357002979401528948491456269593772801 : Int) * 1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961 := rfl
  have hBridge19 : (q11EdgeS004G036082F02LogP3 * (q11EdgeS004G036082F02LogY ^ 2)) = q11EdgeS004G036082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 3 q11EdgeS004G036082F02LogP3 q11EdgeS004G036082F02LogP4 q11EdgeS004G036082F02LogP3_exact hBridge19
theorem q11EdgeS004G036082F02LogP5_exact : (q11EdgeS004G036082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F02LogP5 := by
  have hBridge1 : q11EdgeS004G036082F02LogP5 = N3.frac (73229785359293826183464342166910280797032500835295864667579476827217100836013107211168218900201467036394137816001) (6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049) := rfl
  have hBridge2 : q11EdgeS004G036082F02LogP4 = N3.frac (1957718338297698035906531487294217656531890949630406723357002979401528948491456269593772801) (1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961) := rfl
  have hBridge3 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt4 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge8 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge10 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge9.trans hBridge8
  have hInt11 : (1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1957718338297698035906531487294217656531890949630406723357002979401528948491456269593772801 : Int) * (37405679829801047083201 : Int) * (6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049 : Int) = (73229785359293826183464342166910280797032500835295864667579476827217100836013107211168218900201467036394137816001 : Int) * 1073277639177888376384349473218414088483595690869729692874976877458829345539804309352487387905032961 * 5723715256374426521225409 := rfl
  have hBridge15 : (q11EdgeS004G036082F02LogP4 * (q11EdgeS004G036082F02LogY ^ 2)) = N3.frac (73229785359293826183464342166910280797032500835295864667579476827217100836013107211168218900201467036394137816001) (6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73229785359293826183464342166910280797032500835295864667579476827217100836013107211168218900201467036394137816001 : Int) * 6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049 = (73229785359293826183464342166910280797032500835295864667579476827217100836013107211168218900201467036394137816001 : Int) * 6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049 := rfl
  have hBridge19 : (q11EdgeS004G036082F02LogP4 * (q11EdgeS004G036082F02LogY ^ 2)) = q11EdgeS004G036082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 4 q11EdgeS004G036082F02LogP4 q11EdgeS004G036082F02LogP5 q11EdgeS004G036082F02LogP4_exact hBridge19
theorem q11EdgeS004G036082F02LogP6_exact : (q11EdgeS004G036082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F02LogP6 := by
  have hBridge1 : q11EdgeS004G036082F02LogP6 = N3.frac (2739209905154797097720541810394941234852478371882974942533703775112029400326806349663085287390433780881213275078599392953951813476099201) (35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041) := rfl
  have hBridge2 : q11EdgeS004G036082F02LogP5 = N3.frac (73229785359293826183464342166910280797032500835295864667579476827217100836013107211168218900201467036394137816001) (6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049) := rfl
  have hBridge3 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hInt4 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge8 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge10 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge9.trans hBridge8
  have hInt11 : (6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73229785359293826183464342166910280797032500835295864667579476827217100836013107211168218900201467036394137816001 : Int) * (37405679829801047083201 : Int) * (35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041 : Int) = (2739209905154797097720541810394941234852478371882974942533703775112029400326806349663085287390433780881213275078599392953951813476099201 : Int) * 6143135597688006610522567683761179311516663852263920153078642828355175017490281936249668602220068402975046815597844255706049 * 5723715256374426521225409 := rfl
  have hBridge15 : (q11EdgeS004G036082F02LogP5 * (q11EdgeS004G036082F02LogY ^ 2)) = N3.frac (2739209905154797097720541810394941234852478371882974942533703775112029400326806349663085287390433780881213275078599392953951813476099201) (35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2739209905154797097720541810394941234852478371882974942533703775112029400326806349663085287390433780881213275078599392953951813476099201 : Int) * 35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041 = (2739209905154797097720541810394941234852478371882974942533703775112029400326806349663085287390433780881213275078599392953951813476099201 : Int) * 35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041 := rfl
  have hBridge19 : (q11EdgeS004G036082F02LogP5 * (q11EdgeS004G036082F02LogY ^ 2)) = q11EdgeS004G036082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02LogY ^ 2) 5 q11EdgeS004G036082F02LogP5 q11EdgeS004G036082F02LogP6 q11EdgeS004G036082F02LogP5_exact hBridge19
def q11EdgeS004G036082F02LogPositive : QI := ⟨((806663194301 : Rat) / 274877906944), ((1613326388603 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082F02LogPositive_exact : logPos q11EdgeS004G036082F02LogArgument q11EdgeS004G036082F02LogK = q11EdgeS004G036082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082F02LogArgument q11EdgeS004G036082F02LogK q11EdgeS004G036082F02LogDown q11EdgeS004G036082F02LogUp q11EdgeS004G036082F02LogY q11EdgeS004G036082F02LogH0 q11EdgeS004G036082F02LogP6 q11EdgeS004G036082F02LogPositive
    q11EdgeS004G036082F02LogDown_exact q11EdgeS004G036082F02LogUp_exact q11EdgeS004G036082F02LogY_exact q11EdgeS004G036082F02LogH0_exact q11EdgeS004G036082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F02LogDown = N3.frac (1292917108127) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082F02LogUp = N3.frac (40403659629) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G036082F02LogY = N3.frac (193405480351) (2392428735903) := rfl
  have hBridge7 : q11EdgeS004G036082F02LogH0 = N3.frac (790093219795421334241912791665038473411502254902794470434680123568243995729814773094241459434779945312961812159272539265649156) (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955) := rfl
  have hBridge8 : q11EdgeS004G036082F02LogP6 = N3.frac (2739209905154797097720541810394941234852478371882974942533703775112029400326806349663085287390433780881213275078599392953951813476099201) (35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1292917108127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1292917108126 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2392428735903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2392428735902 rfl
  have hInt15 : (0 : Int) * 2392428735903 ≤ (193405480351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193405480351 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G036082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (193405480351 : Int) * (790093219795421334241912791665038473411502254902794470434680123568243995729814773094241459434779945312961812159272539265649156 : Int) * (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 : Int) = (152808358696601685099490467909028155043047335297994609366645977067748266123696419002547840053962896279234890307183537975396383810017733756 : Int) * 2392428735903 * 788369068369960848350396186082684678311305194373869752978425829638914127244586181818707470618242111715131008001723346148942955 := rfl
  have hBridge21 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0) = N3.frac (152808358696601685099490467909028155043047335297994609366645977067748266123696419002547840053962896279234890307183537975396383810017733756) (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (152808358696601685099490467909028155043047335297994609366645977067748266123696419002547840053962896279234890307183537975396383810017733756 : Int) * (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 : Int) = (305616717393203370198980935818056310086094670595989218733291954135496532247392838005095680107925792558469780614367075950792767620035467512 : Int) * 1 * 1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) = N3.frac (305616717393203370198980935818056310086094670595989218733291954135496532247392838005095680107925792558469780614367075950792767620035467512) (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (84121524013097194666073710512521946507333164212437297320255556863782968080550481377680792928787155986563766616405611220877290396116370273222447530481460183669023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193405480351 : Int) * (2739209905154797097720541810394941234852478371882974942533703775112029400326806349663085287390433780881213275078599392953951813476099201 : Int) * (84121524013097194666073710512521946507333164212437297320255556863782968080550481377680792928787155986563766616405611220877290396116370273222447530481460183669023 : Int) = (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551 : Int) * 2392428735903 * 35161558942463674656135164794378668377768513412924013265701380603445486285567125685695159665687775150572125884217396154719309400204488801559973799041 := rfl
  have hBridge31 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) = N3.frac (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551) (84121524013097194666073710512521946507333164212437297320255556863782968080550481377680792928787155986563766616405611220877290396116370273222447530481460183669023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2392428735903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (193405480351 : Int) * (193405480351 : Int) * (5723715256374426521225409 : Int) = (37405679829801047083201 : Int) * 2392428735903 * 2392428735903 := rfl
  have hBridge36 : (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) = N3.frac (37405679829801047083201) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G036082F02LogY ^ 2) = (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogY) := pow_two q11EdgeS004G036082F02LogY
  have hBridge38 : (q11EdgeS004G036082F02LogY ^ 2) = N3.frac (37405679829801047083201) (5723715256374426521225409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5723715256374426521225409 - (37405679829801047083201 : Int) * 1) * (5723715256374426521225409 : Int) = (5686309576544625474142208 : Int) * 1 * 5723715256374426521225409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2)) = N3.frac (5686309576544625474142208) (5723715256374426521225409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (84121524013097194666073710512521946507333164212437297320255556863782968080550481377680792928787155986563766616405611220877290396116370273222447530481460183669023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5723715256374426521225409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (83571772208004430542053477907507442555383170909579149831693366527807407277726788605834452749903154291286672876462869424786500452001952657430704394125906727141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5686309576544625474142208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551 : Int) * 5723715256374426521225409 * (83571772208004430542053477907507442555383170909579149831693366527807407277726788605834452749903154291286672876462869424786500452001952657430704394125906727141376 : Int) = (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551 : Int) * 84121524013097194666073710512521946507333164212437297320255556863782968080550481377680792928787155986563766616405611220877290396116370273222447530481460183669023 * (5686309576544625474142208 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))) = N3.frac (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551) (83571772208004430542053477907507442555383170909579149831693366527807407277726788605834452749903154291286672876462869424786500452001952657430704394125906727141376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83571772208004430542053477907507442555383170909579149831693366527807407277726788605834452749903154291286672876462869424786500452001952657430704394125906727141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551 : Int) * (41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688 : Int) = (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551 : Int) * 1 * 83571772208004430542053477907507442555383170909579149831693366527807407277726788605834452749903154291286672876462869424786500452001952657430704394125906727141376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2)))) = N3.frac (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551) (41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G036082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G036082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G036082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G036082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((40403659629 : Int) * 1099511627776 - (1292917108127 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G036082F02LogUp - q11EdgeS004G036082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1292917108127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1292917108127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1292917108127 : Int) = (1 : Int) * 1099511627776 * (1292917108127 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G036082F02LogUp - q11EdgeS004G036082F02LogDown) / q11EdgeS004G036082F02LogDown) = N3.frac (1) (1292917108127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((305616717393203370198980935818056310086094670595989218733291954135496532247392838005095680107925792558469780614367075950792767620035467512 : Int) * 41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688 - (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551 : Int) * 1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365) * (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) = (2606746900297453131731112197142364497559612255700824727941599012613343910002438022256600078095249493273011669054257951440651926782022545794855766579771460742592609 : Int) * 1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 * 41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) = N3.frac (2606746900297453131731112197142364497559612255700824727941599012613343910002438022256600078095249493273011669054257951440651926782022545794855766579771460742592609) (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G036082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2606746900297453131731112197142364497559612255700824727941599012613343910002438022256600078095249493273011669054257951440651926782022545794855766579771460742592609 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880) * (1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 : Int) = (4502387178057401484183094020462618336672953045486495299589105411942408932589136759990576848031182365949718250583824053393045108464402534626411105900027941925386513460588023537809 : Int) * 16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) + ((q11EdgeS004G036082F02LogK : Rat) * L2.lo)) = N3.frac (4502387178057401484183094020462618336672953045486495299589105411942408932589136759990576848031182365949718250583824053393045108464402534626411105900027941925386513460588023537809) (1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((305616717393203370198980935818056310086094670595989218733291954135496532247392838005095680107925792558469780614367075950792767620035467512 : Int) * 41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688 + (529778207488680683696582075999412774547060682136865181119627599632684125008640458438345877020427728673588133538254412874556055309052521027132299551 : Int) * 1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365) * (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) = (2606746900297861060950878481268810865758131803537225964666844398802806023254155189032856731248247019598317398405336614303476382679935953957443737020962352613246879 : Int) * 1886116813665371213156539830279029666368862086889914920692542176833871356381333811468871635448543489222632184711601163072638896990307413365 * 41785886104002215271026738953753721277691585454789574915846683263903703638863394302917226374951577145643336438231434712393250226000976328715352197062953363570688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) = N3.frac (2606746900297861060950878481268810865758131803537225964666844398802806023254155189032856731248247019598317398405336614303476382679935953957443737020962352613246879) (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1292917108127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2606746900297861060950878481268810865758131803537225964666844398802806023254155189032856731248247019598317398405336614303476382679935953957443737020962352613246879 : Int) * 1292917108127 + (1 : Int) * 16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880) * (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) = (2606746900310303905158691849970057099613471051621708095205227495025418865218600055030776459312428011694993538299677632461105860855463706049589733569143900099004319 : Int) * 16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 * 1292917108127 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) + ((q11EdgeS004G036082F02LogUp - q11EdgeS004G036082F02LogDown) / q11EdgeS004G036082F02LogDown)) = N3.frac (2606746900310303905158691849970057099613471051621708095205227495025418865218600055030776459312428011694993538299677632461105860855463706049589733569143900099004319) (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G036082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2606746900310303905158691849970057099613471051621708095205227495025418865218600055030776459312428011694993538299677632461105860855463706049589733569143900099004319 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880) * (1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 : Int) = (4502387178058627029445614802688022695877363595976842598977158688387077788312190303558290402873275656817378238783329392998829016563416585082631691946000188372247146584317438304111 : Int) * 16087566150040852879345294497195182691911260400093986342600973056602925900962406806623132154356357201072684528719102364271401337010375886555410595869237044974714880 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) + ((q11EdgeS004G036082F02LogUp - q11EdgeS004G036082F02LogDown) / q11EdgeS004G036082F02LogDown)) + ((q11EdgeS004G036082F02LogK : Rat) * L2.hi)) = N3.frac (4502387178058627029445614802688022695877363595976842598977158688387077788312190303558290402873275656817378238783329392998829016563416585082631691946000188372247146584317438304111) (1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3226652777204 : Int) * 1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 ≤ (4502387178057401484183094020462618336672953045486495299589105411942408932589136759990576848031182365949718250583824053393045108464402534626411105900027941925386513460588023537809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264311925778553652936594968623478229020221364407045323356223015718399417945999170402912119846294474542274551259777166856054014503219301162850985777652551856472582186975870582784 rfl
  have hInt114 : (4502387178057401484183094020462618336672953045486495299589105411942408932589136759990576848031182365949718250583824053393045108464402534626411105900027941925386513460588023537809 : Int) * 1099511627776 < ((3226652777204 : Int)+1) * 1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269917939299500096085440105343042337148683931927601506496927643518787576698395399625691639381110806626919148454797872461210669888791949004558014225135710031527417813024129417215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) + ((q11EdgeS004G036082F02LogK : Rat) * L2.lo))) = N3.frac (3226652777204) 1099511627776 := root129_rdn_cert (3226652777204 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3226652777206 : Int)-1) * 1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 < (4502387178058627029445614802688022695877363595976842598977158688387077788312190303558290402873275656817378238783329392998829016563416585082631691946000188372247146584317438304111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77583327207890413597714623304610351081310193796465164991043909827107560643269763303749245768358214716148239504349065992517727925300039323058245082031300854145023655538522587135 rfl
  have hInt118 : (4502387178058627029445614802688022695877363595976842598977158688387077788312190303558290402873275656817378238783329392998829016563416585082631691946000188372247146584317438304111 : Int) * 1099511627776 ≤ (3226652777206 : Int) * 1534229865078053749022035073966520566168905296334646829853150659237186994644394570028603759227405281169193699714575039317264684392011250167409000002788261888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1456646537870163335424320450661910215087595102538181664862106749410079434001124806724854513459047066453045460210225973324746956466711210844350754920756961033854976344461477412864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) + ((q11EdgeS004G036082F02LogUp - q11EdgeS004G036082F02LogDown) / q11EdgeS004G036082F02LogDown)) + ((q11EdgeS004G036082F02LogK : Rat) * L2.hi))) = N3.frac (3226652777206) 1099511627776 := root129_rup_cert (3226652777206 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G036082F02LogPositive.lo = N3.frac (806663194301) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G036082F02LogPositive.hi = N3.frac (1613326388603) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3226652777204 : Int) * 274877906944 = (806663194301 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) + ((q11EdgeS004G036082F02LogK : Rat) * L2.lo))) = q11EdgeS004G036082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3226652777206 : Int) * 549755813888 = (1613326388603 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F02LogY * q11EdgeS004G036082F02LogP6) / ((1 : Rat) - (q11EdgeS004G036082F02LogY ^ 2))))) + ((q11EdgeS004G036082F02LogUp - q11EdgeS004G036082F02LogDown) / q11EdgeS004G036082F02LogDown)) + ((q11EdgeS004G036082F02LogK : Rat) * L2.hi))) = q11EdgeS004G036082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G036082F02LogValue : QI := ⟨((806663194301 : Rat) / 274877906944), ((1613326388603 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082F02LogValue_exact : logI q11EdgeS004G036082F02LogArgument = q11EdgeS004G036082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082F02LogArgument q11EdgeS004G036082F02LogK q11EdgeS004G036082F02LogPositive q11EdgeS004G036082F02LogValue q11EdgeS004G036082F02LogK_exact q11EdgeS004G036082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F02LogArgument = N3.frac (802167139634017532961715353435881) (42635761986558428646282376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42635761986558428646282376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42635761986558428646282376562499 rfl
  have hInt7 : (0 : Int) * 42635761986558428646282376562500 < (802167139634017532961715353435881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802167139634017532961715353435880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F02LogPositive.lo = N3.frac (806663194301) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G036082F02LogPositive.hi = N3.frac (1613326388603) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G036082F02LogValue.lo = N3.frac (806663194301) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G036082F02LogValue.hi = N3.frac (1613326388603) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (806663194301 : Int) * 274877906944 = (806663194301 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G036082F02LogPositive.lo = q11EdgeS004G036082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1613326388603 : Int) * 549755813888 = (1613326388603 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G036082F02LogPositive.hi = q11EdgeS004G036082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082F02AtanMagnitude : Rat := ((27534088309768109 : Rat) / 6636348437500000)
def q11EdgeS004G036082F02AtanReduced : Rat := ((6636348437500000 : Rat) / 27534088309768109)
def q11EdgeS004G036082F02AtanRatio : Rat := ((-988694559768109 : Rat) / 116772701676572436)
def q11EdgeS004G036082F02AtanDown : Rat := ((-1163672191 : Rat) / 137438953472)
def q11EdgeS004G036082F02AtanUp : Rat := ((-9309377527 : Rat) / 1099511627776)
def q11EdgeS004G036082F02AtanIndex : Nat := 1
theorem q11EdgeS004G036082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082F02AtanArgument = q11EdgeS004G036082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082F02AtanArgument = N3.frac (27534088309768109) (6636348437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (0 : Int) * 6636348437500000 ≤ (27534088309768109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27534088309768109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082F02AtanMagnitude = N3.frac (27534088309768109) (6636348437500000) := rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27534088309768109 : Int) * 6636348437500000 = (27534088309768109 : Int) * 6636348437500000 := rfl
  have hBridge11 : q11EdgeS004G036082F02AtanArgument = q11EdgeS004G036082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082F02AtanMagnitude = q11EdgeS004G036082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G036082F02AtanMagnitude = N3.frac (27534088309768109) (6636348437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (1 : Int) * 6636348437500000 < (27534088309768109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20897739872268108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6636348437500000 * (27534088309768109 : Int) = (6636348437500000 : Int) * 1 * (27534088309768109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082F02AtanMagnitude) = N3.frac (6636348437500000) (27534088309768109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082F02AtanReduced = N3.frac (6636348437500000) (27534088309768109) := rfl
  have hInt14 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6636348437500000 : Int) * 27534088309768109 = (6636348437500000 : Int) * 27534088309768109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082F02AtanMagnitude) = q11EdgeS004G036082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082F02AtanIndex_exact : atIdx q11EdgeS004G036082F02AtanReduced = q11EdgeS004G036082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G036082F02AtanReduced = N3.frac (6636348437500000) (27534088309768109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27534088309768109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27534088309768108 rfl
  have hInt12 : (1 : Int) * 27534088309768109 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25556699190231891 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27534088309768109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27534088309768108 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6636348437500000 : Int) * 8 < (3 : Int) * 27534088309768109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29511477429304326 rfl
  have hBridge25 : q11EdgeS004G036082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G036082F02AtanIndex]
theorem q11EdgeS004G036082F02AtanRatio_exact : (q11EdgeS004G036082F02AtanReduced - (q11EdgeS004G036082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082F02AtanReduced * ((q11EdgeS004G036082F02AtanIndex : Rat) / 4)) = q11EdgeS004G036082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G036082F02AtanReduced = N3.frac (6636348437500000) (27534088309768109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G036082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G036082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110136353239072436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6636348437500000 : Int) * 4 - (1 : Int) * 27534088309768109) * (110136353239072436 : Int) = (-988694559768109 : Int) * 27534088309768109 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082F02AtanReduced - ((q11EdgeS004G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-988694559768109) (110136353239072436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6636348437500000 : Int) * (1 : Int) * (27534088309768109 : Int) = (1659087109375000 : Int) * 27534088309768109 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082F02AtanReduced * ((q11EdgeS004G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1659087109375000) (27534088309768109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27534088309768109 + (1659087109375000 : Int) * 1) * (27534088309768109 : Int) = (29193175419143109 : Int) * 1 * 27534088309768109 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082F02AtanReduced * ((q11EdgeS004G036082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (29193175419143109) (27534088309768109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (110136353239072436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27534088309768109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116772701676572436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29193175419143109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-988694559768109 : Int) * 27534088309768109 * (116772701676572436 : Int) = (-988694559768109 : Int) * 110136353239072436 * (29193175419143109 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082F02AtanReduced - ((q11EdgeS004G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F02AtanReduced * ((q11EdgeS004G036082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-988694559768109) (116772701676572436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082F02AtanRatio = N3.frac (-988694559768109) (116772701676572436) := rfl
  have hInt35 : (116772701676572436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (116772701676572436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-988694559768109 : Int) * 116772701676572436 = (-988694559768109 : Int) * 116772701676572436 := rfl
  have hBridge38 : ((q11EdgeS004G036082F02AtanReduced - ((q11EdgeS004G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F02AtanReduced * ((q11EdgeS004G036082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082F02AtanDown_exact : rdn q11EdgeS004G036082F02AtanRatio = q11EdgeS004G036082F02AtanDown := by
  have hBridge1 : q11EdgeS004G036082F02AtanRatio = N3.frac (-988694559768109) (116772701676572436) := rfl
  have hInt2 : 0 < (116772701676572436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-9309377528 : Int) * 116772701676572436 ≤ (-988694559768109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87822112079222624 rfl
  have hInt4 : (-988694559768109 : Int) * 1099511627776 < ((-9309377528 : Int)+1) * 116772701676572436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28950589597349811 rfl
  have hBridge5 : (rdn q11EdgeS004G036082F02AtanRatio) = N3.frac (-9309377528) 1099511627776 := root129_rdn_cert (-9309377528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-9309377528 : Int) * 137438953472 = (-1163672191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082F02AtanRatio) = q11EdgeS004G036082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082F02AtanUp_exact : rup q11EdgeS004G036082F02AtanRatio = q11EdgeS004G036082F02AtanUp := by
  have hBridge1 : q11EdgeS004G036082F02AtanRatio = N3.frac (-988694559768109) (116772701676572436) := rfl
  have hInt2 : 0 < (116772701676572436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-9309377527 : Int)-1) * 116772701676572436 < (-988694559768109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87822112079222623 rfl
  have hInt4 : (-988694559768109 : Int) * 1099511627776 ≤ (-9309377527 : Int) * 116772701676572436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28950589597349812 rfl
  have hBridge5 : (rup q11EdgeS004G036082F02AtanRatio) = N3.frac (-9309377527) 1099511627776 := root129_rup_cert (-9309377527 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F02AtanUp = N3.frac (-9309377527) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-9309377527 : Int) * 1099511627776 = (-9309377527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082F02AtanRatio) = q11EdgeS004G036082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082F02AtanH0 : Rat := ((757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007 : Rat) / (315 * 2 ^ 370))
def q11EdgeS004G036082F02AtanH1 : Rat := ((13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313 : Rat) / (315 * 2 ^ 296))
def q11EdgeS004G036082F02AtanH2 : Rat := ((424597418534365737648238748068267224102781369759302527744833475722607 : Rat) / (315 * 2 ^ 222))
def q11EdgeS004G036082F02AtanH3 : Rat := ((3211128267150398614000497779027306669604821789 : Rat) / (63 * 2 ^ 148))
def q11EdgeS004G036082F02AtanH4 : Rat := ((18888358004504675339845 : Rat) / (9 * 2 ^ 74))
def q11EdgeS004G036082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F02AtanP1 : Rat := ((1354132968106740481 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G036082F02AtanP2 : Rat := ((1833676095313570632695948746284111361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G036082F02AtanP3 : Rat := ((2483041253493343759942175292543022584443162457330704641 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G036082F02AtanP4 : Rat := ((3362368022524422971635499780502127762875408149508726710905325877449272321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G036082F02AtanP5 : Rat := ((4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G036082F02AtanP6 : Rat := ((6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G036082F02AtanH6_exact : hsum (-q11EdgeS004G036082F02AtanDown ^ 2) 6 0 = q11EdgeS004G036082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge8 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (-1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082F02AtanH5_exact : hsum (-q11EdgeS004G036082F02AtanDown ^ 2) 5 1 = q11EdgeS004G036082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge8 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (-1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1354132968106740481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH6)) = q11EdgeS004G036082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F02AtanDown ^ 2) 5 0 q11EdgeS004G036082F02AtanH6 q11EdgeS004G036082F02AtanH5 q11EdgeS004G036082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0452cff47b6be41d : q11EdgeS004G036082F02AtanH4 = N3.frac (18888358004504675339845) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanH4_exact : hsum (-q11EdgeS004G036082F02AtanDown ^ 2) 4 2 = q11EdgeS004G036082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge8 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (-1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F02AtanH4 = N3.frac (18888358004504675339845) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0452cff47b6be41d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1354132968106740481 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-123102997100612771 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH5) = N3.frac (-123102997100612771) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-123102997100612771 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18888358004504675339845 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH5)) = N3.frac (18888358004504675339845) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18888358004504675339845 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18888358004504675339845 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH5)) = q11EdgeS004G036082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F02AtanDown ^ 2) 4 1 q11EdgeS004G036082F02AtanH5 q11EdgeS004G036082F02AtanH4 q11EdgeS004G036082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c32a21632c523ea3 : q11EdgeS004G036082F02AtanH3 = N3.frac (3211128267150398614000497779027306669604821789) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanH3_exact : hsum (-q11EdgeS004G036082F02AtanDown ^ 2) 3 3 = q11EdgeS004G036082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge8 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (-1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F02AtanH3 = N3.frac (3211128267150398614000497779027306669604821789) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c32a21632c523ea3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F02AtanH4 = N3.frac (18888358004504675339845) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0452cff47b6be41d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1354132968106740481 : Int) * (18888358004504675339845 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-25577348287302625806521747722483893765445 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH4) = N3.frac (-25577348287302625806521747722483893765445) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-25577348287302625806521747722483893765445 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3211128267150398614000497779027306669604821789 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH4)) = N3.frac (3211128267150398614000497779027306669604821789) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3211128267150398614000497779027306669604821789 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3211128267150398614000497779027306669604821789 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH4)) = q11EdgeS004G036082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F02AtanDown ^ 2) 3 2 q11EdgeS004G036082F02AtanH4 q11EdgeS004G036082F02AtanH3 q11EdgeS004G036082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1c9339a0103250e2 : q11EdgeS004G036082F02AtanH2 = N3.frac (424597418534365737648238748068267224102781369759302527744833475722607) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanH2_exact : hsum (-q11EdgeS004G036082F02AtanDown ^ 2) 2 4 = q11EdgeS004G036082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge8 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (-1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F02AtanH2 = N3.frac (424597418534365737648238748068267224102781369759302527744833475722607) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1c9339a0103250e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F02AtanH3 = N3.frac (3211128267150398614000497779027306669604821789) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c32a21632c523ea3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1354132968106740481 : Int) * (3211128267150398614000497779027306669604821789 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-4348294651367823553347910458391801400730979142297766509677140509 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH3) = N3.frac (-4348294651367823553347910458391801400730979142297766509677140509) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-4348294651367823553347910458391801400730979142297766509677140509 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (424597418534365737648238748068267224102781369759302527744833475722607 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH3)) = N3.frac (424597418534365737648238748068267224102781369759302527744833475722607) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (424597418534365737648238748068267224102781369759302527744833475722607 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (424597418534365737648238748068267224102781369759302527744833475722607 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH3)) = q11EdgeS004G036082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F02AtanDown ^ 2) 2 3 q11EdgeS004G036082F02AtanH3 q11EdgeS004G036082F02AtanH2 q11EdgeS004G036082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14516404d1f95202 : q11EdgeS004G036082F02AtanH1 = N3.frac (13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanH1_exact : hsum (-q11EdgeS004G036082F02AtanDown ^ 2) 1 5 = q11EdgeS004G036082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge8 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (-1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F02AtanH1 = N3.frac (13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_14516404d1f95202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F02AtanH2 = N3.frac (424597418534365737648238748068267224102781369759302527744833475722607) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1c9339a0103250e2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1354132968106740481 : Int) * (424597418534365737648238748068267224102781369759302527744833475722607 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-574961362610400619004835389760779775563065137624535454350960507182009132071108893753967 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH2) = N3.frac (-574961362610400619004835389760779775563065137624535454350960507182009132071108893753967) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-574961362610400619004835389760779775563065137624535454350960507182009132071108893753967 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH2)) = N3.frac (13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH2)) = q11EdgeS004G036082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F02AtanDown ^ 2) 1 4 q11EdgeS004G036082F02AtanH2 q11EdgeS004G036082F02AtanH1 q11EdgeS004G036082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6f6e2733f09f3d4 : q11EdgeS004G036082F02AtanH0 = N3.frac (757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanH0_exact : hsum (-q11EdgeS004G036082F02AtanDown ^ 2) 0 6 = q11EdgeS004G036082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge8 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (-1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F02AtanH0 = N3.frac (757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e6f6e2733f09f3d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F02AtanH1 = N3.frac (13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_14516404d1f95202
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1354132968106740481 : Int) * (13367473633332454540517669994796783402124698268295082109345320738380945270564826025434791313 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-18101336747193070963052992557064202949416131329746486551669163822661755064589568161640422122769534842884241553 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH1) = N3.frac (-18101336747193070963052992557064202949416131329746486551669163822661755064589568161640422122769534842884241553) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-18101336747193070963052992557064202949416131329746486551669163822661755064589568161640422122769534842884241553 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH1)) = N3.frac (757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F02AtanDown ^ 2)) * q11EdgeS004G036082F02AtanH1)) = q11EdgeS004G036082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F02AtanDown ^ 2) 0 5 q11EdgeS004G036082F02AtanH1 q11EdgeS004G036082F02AtanH0 q11EdgeS004G036082F02AtanH1_exact hBridge33
theorem q11EdgeS004G036082F02AtanP0_exact : (q11EdgeS004G036082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db0551c7f2f782d1 : q11EdgeS004G036082F02AtanP1 = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanP1_exact : (q11EdgeS004G036082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G036082F02AtanP1 = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_db0551c7f2f782d1
  have hBridge2 : q11EdgeS004G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge10 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1354132968106740481 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F02AtanP0 * (q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1354132968106740481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (1354132968106740481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F02AtanP0 * (q11EdgeS004G036082F02AtanDown ^ 2)) = q11EdgeS004G036082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02AtanDown ^ 2) 0 q11EdgeS004G036082F02AtanP0 q11EdgeS004G036082F02AtanP1 q11EdgeS004G036082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58fe56d115d4db14 : q11EdgeS004G036082F02AtanP2 = N3.frac (1833676095313570632695948746284111361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanP2_exact : (q11EdgeS004G036082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G036082F02AtanP2 = N3.frac (1833676095313570632695948746284111361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_58fe56d115d4db14
  have hBridge2 : q11EdgeS004G036082F02AtanP1 = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_db0551c7f2f782d1
  have hBridge3 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge10 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1354132968106740481 : Int) * (1354132968106740481 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1833676095313570632695948746284111361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F02AtanP1 * (q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (1833676095313570632695948746284111361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1833676095313570632695948746284111361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1833676095313570632695948746284111361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F02AtanP1 * (q11EdgeS004G036082F02AtanDown ^ 2)) = q11EdgeS004G036082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02AtanDown ^ 2) 1 q11EdgeS004G036082F02AtanP1 q11EdgeS004G036082F02AtanP2 q11EdgeS004G036082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9095028012dc7a87 : q11EdgeS004G036082F02AtanP3 = N3.frac (2483041253493343759942175292543022584443162457330704641) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanP3_exact : (q11EdgeS004G036082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G036082F02AtanP3 = N3.frac (2483041253493343759942175292543022584443162457330704641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9095028012dc7a87
  have hBridge2 : q11EdgeS004G036082F02AtanP2 = N3.frac (1833676095313570632695948746284111361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_58fe56d115d4db14
  have hBridge3 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge10 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1833676095313570632695948746284111361 : Int) * (1354132968106740481 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2483041253493343759942175292543022584443162457330704641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F02AtanP2 * (q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (2483041253493343759942175292543022584443162457330704641) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2483041253493343759942175292543022584443162457330704641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2483041253493343759942175292543022584443162457330704641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F02AtanP2 * (q11EdgeS004G036082F02AtanDown ^ 2)) = q11EdgeS004G036082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02AtanDown ^ 2) 2 q11EdgeS004G036082F02AtanP2 q11EdgeS004G036082F02AtanP3 q11EdgeS004G036082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fef13532dd71e938 : q11EdgeS004G036082F02AtanP4 = N3.frac (3362368022524422971635499780502127762875408149508726710905325877449272321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanP4_exact : (q11EdgeS004G036082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G036082F02AtanP4 = N3.frac (3362368022524422971635499780502127762875408149508726710905325877449272321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fef13532dd71e938
  have hBridge2 : q11EdgeS004G036082F02AtanP3 = N3.frac (2483041253493343759942175292543022584443162457330704641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9095028012dc7a87
  have hBridge3 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge10 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2483041253493343759942175292543022584443162457330704641 : Int) * (1354132968106740481 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3362368022524422971635499780502127762875408149508726710905325877449272321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F02AtanP3 * (q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (3362368022524422971635499780502127762875408149508726710905325877449272321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3362368022524422971635499780502127762875408149508726710905325877449272321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3362368022524422971635499780502127762875408149508726710905325877449272321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F02AtanP3 * (q11EdgeS004G036082F02AtanDown ^ 2)) = q11EdgeS004G036082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02AtanDown ^ 2) 3 q11EdgeS004G036082F02AtanP3 q11EdgeS004G036082F02AtanP4 q11EdgeS004G036082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f0527b2f7216dc3 : q11EdgeS004G036082F02AtanP5 = N3.frac (4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanP5_exact : (q11EdgeS004G036082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G036082F02AtanP5 = N3.frac (4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0f0527b2f7216dc3
  have hBridge2 : q11EdgeS004G036082F02AtanP4 = N3.frac (3362368022524422971635499780502127762875408149508726710905325877449272321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fef13532dd71e938
  have hBridge3 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge10 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3362368022524422971635499780502127762875408149508726710905325877449272321 : Int) * (1354132968106740481 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F02AtanP4 * (q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F02AtanP4 * (q11EdgeS004G036082F02AtanDown ^ 2)) = q11EdgeS004G036082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02AtanDown ^ 2) 4 q11EdgeS004G036082F02AtanP4 q11EdgeS004G036082F02AtanP5 q11EdgeS004G036082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b38528386769aa9 : q11EdgeS004G036082F02AtanP6 = N3.frac (6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanP6_exact : (q11EdgeS004G036082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G036082F02AtanP6 = N3.frac (6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7b38528386769aa9
  have hBridge2 : q11EdgeS004G036082F02AtanP5 = N3.frac (4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0f0527b2f7216dc3
  have hBridge3 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1163672191 : Int) * (-1163672191 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1354132968106740481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F02AtanDown ^ 2) = (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanDown) := pow_two q11EdgeS004G036082F02AtanDown
  have hBridge10 : (q11EdgeS004G036082F02AtanDown ^ 2) = N3.frac (1354132968106740481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4553093390208188511091434874174517401103868190638414851888988300257169827096661108643526401 : Int) * (1354132968106740481 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F02AtanP5 * (q11EdgeS004G036082F02AtanDown ^ 2)) = N3.frac (6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F02AtanP5 * (q11EdgeS004G036082F02AtanDown ^ 2)) = q11EdgeS004G036082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F02AtanDown ^ 2) 5 q11EdgeS004G036082F02AtanP5 q11EdgeS004G036082F02AtanP6 q11EdgeS004G036082F02AtanP5_exact hBridge19
def q11EdgeS004G036082F02AtanSeries : QI := ⟨((-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069 : Rat) / (4095 * 2 ^ 481)), ((-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS004G036082F02AtanShifted : QI := ⟨((576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043 : Rat) / (390529632568359375 * 2 ^ 481)), ((576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS004G036082F02AtanPositive : QI := ⟨((3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139 : Rat) / (390529632568359375 * 2 ^ 481)), ((3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS004G036082F02AtanValue : QI := ⟨((1467061092595 : Rat) / 1099511627776), ((1467061092597 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d3d42851b6cfe19b : q11EdgeS004G036082F02AtanSeries.lo = N3.frac (-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10ffb062008e8eaf : q11EdgeS004G036082F02AtanSeries.hi = N3.frac (-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanSeries_exact : atser q11EdgeS004G036082F02AtanRatio = q11EdgeS004G036082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082F02AtanRatio q11EdgeS004G036082F02AtanDown q11EdgeS004G036082F02AtanUp q11EdgeS004G036082F02AtanH0 q11EdgeS004G036082F02AtanP6 q11EdgeS004G036082F02AtanSeries
    q11EdgeS004G036082F02AtanDown_exact q11EdgeS004G036082F02AtanUp_exact q11EdgeS004G036082F02AtanH0_exact q11EdgeS004G036082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F02AtanDown = N3.frac (-1163672191) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G036082F02AtanUp = N3.frac (-9309377527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082F02AtanH0 = N3.frac (757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e6f6e2733f09f3d4
  have hBridge7 : q11EdgeS004G036082F02AtanP6 = N3.frac (6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7b38528386769aa9
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1163672191 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163672190 rfl
  have hBridge11 : q11EdgeS004G036082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-1163672191 : Int) * (757527794162780452917067808307811487347350746844537911008792106613606681385903509955489108496868223315138061617007 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (-881514027976799740297976637789118995896460421626069767286164130966561277340573253944494323361187362063403991629355538552337 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanH0) = N3.frac (-881514027976799740297976637789118995896460421626069767286164130966561277340573253944494323361187362063403991629355538552337) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G036082F02AtanDown) = N3.frac (1163672191) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1163672191) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1163672191 : Int) * (6165493866549795824936488357357219391773989974606683339833060231912690911019271260980613299603091433578938881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7174613756285062518206495842651866459293326290562593565306734774304809153131581431488643086872868838886134779108358271 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G036082F02AtanDown) * q11EdgeS004G036082F02AtanP6) = N3.frac (7174613756285062518206495842651866459293326290562593565306734774304809153131581431488643086872868838886134779108358271) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7174613756285062518206495842651866459293326290562593565306734774304809153131581431488643086872868838886134779108358271 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7174613756285062518206495842651866459293326290562593565306734774304809153131581431488643086872868838886134779108358271 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G036082F02AtanDown) * q11EdgeS004G036082F02AtanP6) / (13 : Rat)) = N3.frac (7174613756285062518206495842651866459293326290562593565306734774304809153131581431488643086872868838886134779108358271) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-881514027976799740297976637789118995896460421626069767286164130966561277340573253944494323361187362063403991629355538552337 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7174613756285062518206495842651866459293326290562593565306734774304809153131581431488643086872868838886134779108358271 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanH0) - (((-q11EdgeS004G036082F02AtanDown) * q11EdgeS004G036082F02AtanP6) / (13 : Rat))) = N3.frac (-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-881514027976799740297976637789118995896460421626069767286164130966561277340573253944494323361187362063403991629355538552337 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7174613756285062518206495842651866459293326290562593565306734774304809153131581431488643086872868838886134779108358271 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-216467279594646798767159513308589775743913965981171293562460092766775297070463303328504889310032932956352285104286261451806193645083742976817937339 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanH0) + (((-q11EdgeS004G036082F02AtanDown) * q11EdgeS004G036082F02AtanP6) / (13 : Rat))) = N3.frac (-216467279594646798767159513308589775743913965981171293562460092766775297070463303328504889310032932956352285104286261451806193645083742976817937339) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-9309377527 : Int) * 137438953472 - (-1163672191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G036082F02AtanUp - q11EdgeS004G036082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-216467279594646798767159513308589775743913965981171293562460092766775297070463303328504889310032932956352285104286261451806193645083742976817937339 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanH0) + (((-q11EdgeS004G036082F02AtanDown) * q11EdgeS004G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F02AtanUp - q11EdgeS004G036082F02AtanDown)) = N3.frac (-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G036082F02AtanSeries.lo = N3.frac (-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3d42851b6cfe19b
  have hBridge53 : q11EdgeS004G036082F02AtanSeries.hi = N3.frac (-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_10ffb062008e8eaf
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanH0) - (((-q11EdgeS004G036082F02AtanDown) * q11EdgeS004G036082F02AtanP6) / (13 : Rat))) = q11EdgeS004G036082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G036082F02AtanDown * q11EdgeS004G036082F02AtanH0) + (((-q11EdgeS004G036082F02AtanDown) * q11EdgeS004G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F02AtanUp - q11EdgeS004G036082F02AtanDown)) = q11EdgeS004G036082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9b8be589278536e3 : q11EdgeS004G036082F02AtanShifted.lo = N3.frac (576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d86867be5df19eb5 : q11EdgeS004G036082F02AtanShifted.hi = N3.frac (576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanShifted_exact : atanS q11EdgeS004G036082F02AtanReduced = q11EdgeS004G036082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082F02AtanReduced q11EdgeS004G036082F02AtanRatio q11EdgeS004G036082F02AtanIndex q11EdgeS004G036082F02AtanSeries q11EdgeS004G036082F02AtanShifted
    q11EdgeS004G036082F02AtanIndex_exact q11EdgeS004G036082F02AtanRatio_exact q11EdgeS004G036082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082F02AtanSeries.lo = N3.frac (-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3d42851b6cfe19b
  have hBridge9 : q11EdgeS004G036082F02AtanSeries.hi = N3.frac (-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_10ffb062008e8eaf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (-216467279594646798767159517828596442203503352451263674433135962121570860124897249471747797122062699429248586942131406181713562143348653815083648069 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G036082F02AtanSeries.lo) = N3.frac (576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (-216467279571393638017233652239843830483746945917279407843596284510113559838863944853314541684870805201095552284197804217605724905725741463777491899 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G036082F02AtanSeries.hi) = N3.frac (576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082F02AtanShifted.lo = N3.frac (576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b8be589278536e3
  have hBridge21 : q11EdgeS004G036082F02AtanShifted.hi = N3.frac (576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d86867be5df19eb5
  have hInt22 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G036082F02AtanSeries.lo) = q11EdgeS004G036082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G036082F02AtanSeries.hi) = q11EdgeS004G036082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d7be4b20aeac9cbd : q11EdgeS004G036082F02AtanPositive.lo = N3.frac (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da8eef8309079133 : q11EdgeS004G036082F02AtanPositive.hi = N3.frac (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F02AtanPositive_exact : atanP q11EdgeS004G036082F02AtanMagnitude = q11EdgeS004G036082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082F02AtanMagnitude q11EdgeS004G036082F02AtanReduced q11EdgeS004G036082F02AtanShifted q11EdgeS004G036082F02AtanPositive
    q11EdgeS004G036082F02AtanReduced_exact q11EdgeS004G036082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F02AtanMagnitude = N3.frac (27534088309768109) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (1 : Int) * 6636348437500000 < (27534088309768109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20897739872268108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082F02AtanShifted.lo = N3.frac (576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b8be589278536e3
  have hBridge24 : q11EdgeS004G036082F02AtanShifted.hi = N3.frac (576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d86867be5df19eb5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (576680350461568024704908481945599368818539843273878911842934085760672220810003542958593753622013081931238447820979110614294886421348774416493562812705099726044981 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F02AtanShifted.hi) = N3.frac (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (576680350459350430481784921341224620162287271294547291561933784858466798624381680965080947252321266069944307136268264623951239192212159346690935820324314536100043 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F02AtanShifted.lo) = N3.frac (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082F02AtanPositive.lo = N3.frac (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d7be4b20aeac9cbd
  have hBridge46 : q11EdgeS004G036082F02AtanPositive.hi = N3.frac (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da8eef8309079133
  have hInt47 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F02AtanShifted.hi) = q11EdgeS004G036082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F02AtanShifted.lo) = q11EdgeS004G036082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082F02AtanValue_exact : atanI q11EdgeS004G036082F02AtanArgument = q11EdgeS004G036082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082F02AtanArgument q11EdgeS004G036082F02AtanMagnitude q11EdgeS004G036082F02AtanPositive q11EdgeS004G036082F02AtanValue
    q11EdgeS004G036082F02AtanMagnitude_exact q11EdgeS004G036082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F02AtanArgument = N3.frac (27534088309768109) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (0 : Int) * 6636348437500000 ≤ (27534088309768109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27534088309768109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F02AtanPositive.lo = N3.frac (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d7be4b20aeac9cbd
  have hBridge10 : q11EdgeS004G036082F02AtanPositive.hi = N3.frac (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da8eef8309079133
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1467061092595 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) ≤ (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2362681125900390030084884867896481963052614077436451400251548399537787021804967724396048589027791895352266800360170752619504241013297944735588266993493047576100864 rfl
  have hInt13 : (3253346196755975302489937867678776220474151200618386305906177849124579655094723457382495137712254969469238760695924858169306803361389000937221223203908510428840139 : Int) * 1099511627776 < ((1467061092595 : Int)+1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75589502751035939517249961816007359998935718517882260402185378398365869443151670744151738281816492003440612920728318264601338440491867033755733006506952423899135 rfl
  have hBridge14 : (rdn q11EdgeS004G036082F02AtanPositive.lo) = N3.frac (1467061092595) 1099511627776 := root129_rdn_cert (1467061092595 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1467061092597 : Int)-1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) < (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2362681144666738859110517237635138545691598853479442288673850070182109386209810309374740253081950594248706381336938995766468842823671065955197225368225496245993471 rfl
  have hInt17 : (3253346196758192896725252781426408098978414446746280372802435899006556745583613988265688708538187382306233903017183746096428987656930111361444378093558244677631797 : Int) * 1099511627776 ≤ (1467061092597 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75589483984687110491617592077350777359950942474891371979883707754043505038309085765460074227657793107001031943960075117636736630118745814146774631774503754006528 rfl
  have hBridge18 : (rup q11EdgeS004G036082F02AtanPositive.hi) = N3.frac (1467061092597) 1099511627776 := root129_rup_cert (1467061092597 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082F02AtanValue.lo = N3.frac (1467061092595) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G036082F02AtanValue.hi = N3.frac (1467061092597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1467061092595 : Int) * 1099511627776 = (1467061092595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082F02AtanPositive.lo) = q11EdgeS004G036082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1467061092597 : Int) * 1099511627776 = (1467061092597 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082F02AtanPositive.hi) = q11EdgeS004G036082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082F02 : EV := ⟨⟨((3657701168553 : Rat) / 1099511627776), ((228606323035 : Rat) / 68719476736)⟩, ⟨((806663194301 : Rat) / 549755813888), ((1613326388603 : Rat) / 1099511627776)⟩, ⟨((1467061092595 : Rat) / 1099511627776), ((1467061092597 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G036082F02AtU_exact : edge q11EdgeS004G036082F02U q11EdgeS004G036082Y = q11EdgeS004G036082F02 := by
  refine q11Edge082_exact q11EdgeS004G036082F02U q11EdgeS004G036082Y q11EdgeS004G036082F02LogArgument q11EdgeS004G036082F02AtanArgument q11EdgeS004G036082F02LogValue q11EdgeS004G036082F02AtanValue q11EdgeS004G036082F02
    q11EdgeS004G036082F02LogArgument_exact q11EdgeS004G036082F02AtanArgument_exact q11EdgeS004G036082F02LogValue_exact q11EdgeS004G036082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F02U = N3.frac (27534088309768109) (6529606572111250) := rfl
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
  have hInt18 : (0 : Int) * 6529606572111250 ≤ (27534088309768109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27534088309768109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082F02LogValue.lo = N3.frac (806663194301) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G036082F02LogValue.hi = N3.frac (1613326388603) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (806663194301 : Int) * (549755813888 : Int) = (806663194301 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.lo) = N3.frac (806663194301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1613326388603 : Int) * (1099511627776 : Int) = (1613326388603 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.hi) = N3.frac (1613326388603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082F02AtanValue.lo = N3.frac (1467061092595) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G036082F02AtanValue.hi = N3.frac (1467061092597) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((806663194301 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (256907380413 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.lo) - (1 : Rat)) = N3.frac (256907380413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27534088309768109 : Int) * (256907380413 : Int) * (3589689175419454006231040000 : Int) = (7073710499722731762678649017 : Int) * 6529606572111250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.lo) - (1 : Rat))) = N3.frac (7073710499722731762678649017) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (1467061092595 : Int) * (358968917541945400623104 : Int) = (486796429477993553515625 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082F02AtanValue.lo) = N3.frac (486796429477993553515625) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7073710499722731762678649017 : Int) * 358968917541945400623104 + (486796429477993553515625 : Int) * 3589689175419454006231040000) * (3589689175419454006231040000 : Int) = (11941674794502667297834899017 : Int) * 3589689175419454006231040000 * 358968917541945400623104 := rfl
  have hBridge57 : ((q11EdgeS004G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F02AtanValue.lo)) = N3.frac (11941674794502667297834899017) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1613326388603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (513814760827 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.hi) - (1 : Rat)) = N3.frac (513814760827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27534088309768109 : Int) * (513814760827 : Int) * (7179378350838908012462080000 : Int) = (14147420999472997613667066143 : Int) * 6529606572111250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.hi) - (1 : Rat))) = N3.frac (14147420999472997613667066143) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (1467061092597 : Int) * (358968917541945400623104 : Int) = (486796429478657188359375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082F02AtanValue.hi) = N3.frac (486796429478657188359375) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14147420999472997613667066143 : Int) * 358968917541945400623104 + (486796429478657188359375 : Int) * 7179378350838908012462080000) * (7179378350838908012462080000 : Int) = (23883349589046141380854566143 : Int) * 7179378350838908012462080000 * 358968917541945400623104 := rfl
  have hBridge77 : ((q11EdgeS004G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F02AtanValue.hi)) = N3.frac (23883349589046141380854566143) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3589689175419454006231040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3657701168553 : Int) * 3589689175419454006231040000 ≤ (11941674794502667297834899017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1466094495700867381767176192 rfl
  have hInt80 : (11941674794502667297834899017 : Int) * 1099511627776 < ((3657701168553 : Int)+1) * 3589689175419454006231040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123594679718586624463863807 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F02AtanValue.lo))) = N3.frac (3657701168553) 1099511627776 := root129_rdn_cert (3657701168553 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7179378350838908012462080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3657701168560 : Int)-1) * 7179378350838908012462080000 < (23883349589046141380854566143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4723453689178231136445267967 rfl
  have hInt84 : (23883349589046141380854566143 : Int) * 1099511627776 ≤ (3657701168560 : Int) * 7179378350838908012462080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2455924661660676876016812032 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F02AtanValue.hi))) = N3.frac (3657701168560) 1099511627776 := root129_rup_cert (3657701168560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082F02.g.lo = N3.frac (3657701168553) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3657701168553 : Int) * 1099511627776 = (3657701168553 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F02AtanValue.lo))) = q11EdgeS004G036082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082F02.g.hi = N3.frac (228606323035) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3657701168560 : Int) * 68719476736 = (228606323035 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F02AtanValue.hi))) = q11EdgeS004G036082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082F02.l.lo = N3.frac (806663194301) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (806663194301 : Int) * 549755813888 = (806663194301 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.lo) = q11EdgeS004G036082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082F02.l.hi = N3.frac (1613326388603) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1613326388603 : Int) * 1099511627776 = (1613326388603 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F02LogValue.hi) = q11EdgeS004G036082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082F02.a.lo = N3.frac (1467061092595) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1467061092595 : Int) * 1099511627776 = (1467061092595 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G036082F02AtanValue.lo = q11EdgeS004G036082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082F02.a.hi = N3.frac (1467061092597) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1467061092597 : Int) * 1099511627776 = (1467061092597 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G036082F02AtanValue.hi = q11EdgeS004G036082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082F02_exact : edge (q11EdgeS004G036082X + frequencyEdge 2) q11EdgeS004G036082Y = q11EdgeS004G036082F02 := by
  rw [q11EdgeS004G036082F02U_exact]
  exact q11EdgeS004G036082F02AtU_exact

end Li2Lean.P0.Q11Data
end
