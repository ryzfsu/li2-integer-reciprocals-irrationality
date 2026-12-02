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
def q11EdgeS004G036082F04U : Rat := ((40593301453990609 : Rat) / 6529606572111250)
def q11EdgeS004G036082F04LogArgument : Rat := ((1691857243518464782134341060190881 : Rat) / 42635761986558428646282376562500)
def q11EdgeS004G036082F04AtanArgument : Rat := ((40593301453990609 : Rat) / 6636348437500000)
theorem q11EdgeS004G036082F04U_exact : q11EdgeS004G036082X + frequencyEdge 4 = q11EdgeS004G036082F04U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 2 + (9 : Int) * 3264803286055625) * (6529606572111250 : Int) = (40593301453990609 : Int) * 3264803286055625 * 2 := rfl
  have hBridge7 : (q11EdgeS004G036082X + frequencyEdge 4) = N3.frac (40593301453990609) (6529606572111250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082F04U = N3.frac (40593301453990609) (6529606572111250) := rfl
  have hInt9 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40593301453990609 : Int) * 6529606572111250 = (40593301453990609 : Int) * 6529606572111250 := rfl
  have hBridge12 : (q11EdgeS004G036082X + frequencyEdge 4) = q11EdgeS004G036082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082F04LogArgument_exact : q11EdgeS004G036082F04U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082F04LogArgument := by
  have hBridge1 : q11EdgeS004G036082F04U = N3.frac (40593301453990609) (6529606572111250) := rfl
  have hInt2 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40593301453990609 : Int) * (40593301453990609 : Int) * (42635761986558428646282376562500 : Int) = (1647816122934556090728091060190881 : Int) * 6529606572111250 * 6529606572111250 := rfl
  have hBridge6 : (q11EdgeS004G036082F04U * q11EdgeS004G036082F04U) = N3.frac (1647816122934556090728091060190881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04U ^ 2) = (q11EdgeS004G036082F04U * q11EdgeS004G036082F04U) := pow_two q11EdgeS004G036082F04U
  have hBridge8 : (q11EdgeS004G036082F04U ^ 2) = N3.frac (1647816122934556090728091060190881) (42635761986558428646282376562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((1647816122934556090728091060190881 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 42635761986558428646282376562500) * (42635761986558428646282376562500 : Int) = (1691857243518464782134341060190881 : Int) * 42635761986558428646282376562500 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082F04U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (1691857243518464782134341060190881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082F04LogArgument = N3.frac (1691857243518464782134341060190881) (42635761986558428646282376562500) := rfl
  have hInt23 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1691857243518464782134341060190881 : Int) * 42635761986558428646282376562500 = (1691857243518464782134341060190881 : Int) * 42635761986558428646282376562500 := rfl
  have hBridge26 : ((q11EdgeS004G036082F04U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082F04AtanArgument_exact : q11EdgeS004G036082F04U / q11EdgeS004G036082Y = q11EdgeS004G036082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G036082F04U = N3.frac (40593301453990609) (6529606572111250) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40593301453990609 : Int) * 5223685257689 * (6636348437500000 : Int) = (40593301453990609 : Int) * 6529606572111250 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082F04U / q11EdgeS004G036082Y) = N3.frac (40593301453990609) (6636348437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082F04AtanArgument = N3.frac (40593301453990609) (6636348437500000) := rfl
  have hInt10 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40593301453990609 : Int) * 6636348437500000 = (40593301453990609 : Int) * 6636348437500000 := rfl
  have hBridge13 : (q11EdgeS004G036082F04U / q11EdgeS004G036082Y) = q11EdgeS004G036082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082F04LogK : Int := 5
def q11EdgeS004G036082F04LogDown : Rat := ((1363450998287 : Rat) / 1099511627776)
def q11EdgeS004G036082F04LogUp : Rat := ((85215687393 : Rat) / 68719476736)
def q11EdgeS004G036082F04LogY : Rat := ((263939370511 : Rat) / 2462962626063)
theorem q11EdgeS004G036082F04LogK_exact : logRed q11EdgeS004G036082F04LogArgument = q11EdgeS004G036082F04LogK := by
  have hBridge1 : q11EdgeS004G036082F04LogArgument = N3.frac (1691857243518464782134341060190881) (42635761986558428646282376562500) := rfl
  have hInt2 : (42635761986558428646282376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-20321243015921066206750573803479 : Int) * 1691857243518464782134341060190881 + (806380385663661611190588138319790 : Int) * 42635761986558428646282376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082F04LogArgument.num = (1691857243518464782134341060190881 : Int) ∧ q11EdgeS004G036082F04LogArgument.den = (42635761986558428646282376562500 : Nat) := N3.canonical hInt2 (-20321243015921066206750573803479) (806380385663661611190588138319790) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1691857243518464782134341060190881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1691857243518464782134341060190881 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1691857243518464782134341060190881 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 105 ≤ 42635761986558428646282376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42635761986558428646282376562500 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42635761986558428646282376562500 = 105 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1691857243518464782134341060190881 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1691857243518464782134341060190881 : Int) * 42635761986558428646282376562500 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082F04LogArgument / pow2z (5 : Int)) = N3.frac (1691857243518464782134341060190881) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1364344383569869716681036050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364344383569869716681036049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1691857243518464782134341060190881 : Int) * 3 ≤ (4 : Int) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381805803724084520321121019427357 rfl
  have hBridge42 : (q11EdgeS004G036082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1364344383569869716681036050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364344383569869716681036049999999 rfl
  have hInt45 : (2 : Int) * 1364344383569869716681036050000000 ≤ (1691857243518464782134341060190881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2346882963415654913040951080572643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G036082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 105 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G036082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1691857243518464782134341060190881 : Int) - (Nat.log2 42635761986558428646282376562500 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G036082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G036082F04LogDown_exact : rdn (q11EdgeS004G036082F04LogArgument / pow2z q11EdgeS004G036082F04LogK) = q11EdgeS004G036082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogArgument = N3.frac (1691857243518464782134341060190881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1691857243518464782134341060190881 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1691857243518464782134341060190881 : Int) * 42635761986558428646282376562500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F04LogArgument / pow2z q11EdgeS004G036082F04LogK) = N3.frac (1691857243518464782134341060190881) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1363450998287 : Int) * 1364344383569869716681036050000000 ≤ (1691857243518464782134341060190881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3132093770083865693915231510656 rfl
  have hInt18 : (1691857243518464782134341060190881 : Int) * 1099511627776 < ((1363450998287 : Int)+1) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361212289799785850987120818489343 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082F04LogArgument / pow2z q11EdgeS004G036082F04LogK)) = N3.frac (1363450998287) 1099511627776 := root129_rdn_cert (1363450998287 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F04LogDown = N3.frac (1363450998287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1363450998287 : Int) * 1099511627776 = (1363450998287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082F04LogArgument / pow2z q11EdgeS004G036082F04LogK)) = q11EdgeS004G036082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F04LogUp_exact : rup (q11EdgeS004G036082F04LogArgument / pow2z q11EdgeS004G036082F04LogK) = q11EdgeS004G036082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogArgument = N3.frac (1691857243518464782134341060190881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1691857243518464782134341060190881 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1691857243518464782134341060190881 : Int) * 42635761986558428646282376562500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F04LogArgument / pow2z q11EdgeS004G036082F04LogK) = N3.frac (1691857243518464782134341060190881) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1363450998288 : Int)-1) * 1364344383569869716681036050000000 < (1691857243518464782134341060190881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132093770083865693915231510655 rfl
  have hInt18 : (1691857243518464782134341060190881 : Int) * 1099511627776 ≤ (1363450998288 : Int) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1361212289799785850987120818489344 rfl
  have hBridge19 : (rup (q11EdgeS004G036082F04LogArgument / pow2z q11EdgeS004G036082F04LogK)) = N3.frac (1363450998288) 1099511627776 := root129_rup_cert (1363450998288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F04LogUp = N3.frac (85215687393) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1363450998288 : Int) * 68719476736 = (85215687393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082F04LogArgument / pow2z q11EdgeS004G036082F04LogK)) = q11EdgeS004G036082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F04LogY_exact : logCoordinate q11EdgeS004G036082F04LogDown = q11EdgeS004G036082F04LogY := by
  have hBridge1 : q11EdgeS004G036082F04LogDown = N3.frac (1363450998287) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1363450998287 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (263939370511 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082F04LogDown - (1 : Rat)) = N3.frac (263939370511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1363450998287 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2462962626063 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082F04LogDown + (1 : Rat)) = N3.frac (2462962626063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263939370511 : Int) * 1099511627776 * (2462962626063 : Int) = (263939370511 : Int) * 1099511627776 * (2462962626063 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082F04LogDown - (1 : Rat)) / (q11EdgeS004G036082F04LogDown + (1 : Rat))) = N3.frac (263939370511) (2462962626063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082F04LogDown = ((q11EdgeS004G036082F04LogDown - (1 : Rat)) / (q11EdgeS004G036082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082F04LogDown = N3.frac (263939370511) (2462962626063) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt23 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263939370511 : Int) * 2462962626063 = (263939370511 : Int) * 2462962626063 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082F04LogDown = q11EdgeS004G036082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082F04LogH0 : Rat := ((3174751639995562392663117596645458191107148647341328255278225761693340884273105777187867986392353427527735165943500952765822348 : Rat) / 3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865)
def q11EdgeS004G036082F04LogH1 : Rat := ((174988232073521851377726408454891092963836707624808119287996156261978630009094184109446347909510835723 : Rat) / 521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585)
def q11EdgeS004G036082F04LogH2 : Rat := ((17330752967286178110380219731261519011537551657718275835602542425010737078368 : Rat) / 85942436105658283006002143271735088015847666974813994135951617757332278930465)
def q11EdgeS004G036082F04LogH3 : Rat := ((408434094825667716304463048764921022238634057300855 : Rat) / 2833492139111434415075815539056964425693826114953997)
def q11EdgeS004G036082F04LogH4 : Rat := ((7483889976996258584809972 : Rat) / 66728033871214640835679659)
def q11EdgeS004G036082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F04LogP1 : Rat := ((69663991305742936401121 : Rat) / 6066184897383149166879969)
def q11EdgeS004G036082F04LogP2 : Rat := ((4853071684646627433001274627001920623410056641 : Rat) / 36798599209239407987997604403337200333686053440961)
def q11EdgeS004G036082F04LogP3 : Rat := ((338084343645369879101948859685082994046728943846092682728503305894561 : Rat) / 223227106767943592223382190316195033807396537596919465288186020148915010209)
def q11EdgeS004G036082F04LogP4 : Rat := ((23552304776318854426810313093531183488746517272791310177465779375326579071600161134828202881 : Rat) / 1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521)
def q11EdgeS004G036082F04LogP5 : Rat := ((1640747555167684509245497678846315971611432226367483380028604301135127981940587113892781919262952910004022183829601 : Rat) / 8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849)
def q11EdgeS004G036082F04LogP6 : Rat := ((114301023418120552552845901344525029374216082495459373782322559390739389409493171046836487597832855070900766349154118104508315848449382721 : Rat) / 49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681)
theorem q11EdgeS004G036082F04LogH6_exact : hsum (q11EdgeS004G036082F04LogY ^ 2) 6 0 = q11EdgeS004G036082F04LogH6 := by
  have hBridge1 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt2 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge6 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge8 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082F04LogH5_exact : hsum (q11EdgeS004G036082F04LogY ^ 2) 5 1 = q11EdgeS004G036082F04LogH5 := by
  have hBridge1 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt2 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge6 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge8 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69663991305742936401121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6066184897383149166879969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH6)) = q11EdgeS004G036082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 5 0 q11EdgeS004G036082F04LogH6 q11EdgeS004G036082F04LogH5 q11EdgeS004G036082F04LogH6_exact hBridge32
theorem q11EdgeS004G036082F04LogH4_exact : hsum (q11EdgeS004G036082F04LogY ^ 2) 4 2 = q11EdgeS004G036082F04LogH4 := by
  have hBridge1 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt2 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge6 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge8 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogH4 = N3.frac (7483889976996258584809972) (66728033871214640835679659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66728033871214640835679659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69663991305742936401121 : Int) * (1 : Int) * (66728033871214640835679659 : Int) = (69663991305742936401121 : Int) * 6066184897383149166879969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH5) = N3.frac (69663991305742936401121) (66728033871214640835679659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66728033871214640835679659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66728033871214640835679659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66728033871214640835679659 + (69663991305742936401121 : Int) * 9) * (66728033871214640835679659 : Int) = (7483889976996258584809972 : Int) * 9 * 66728033871214640835679659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH5)) = N3.frac (7483889976996258584809972) (66728033871214640835679659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66728033871214640835679659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66728033871214640835679659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7483889976996258584809972 : Int) * 66728033871214640835679659 = (7483889976996258584809972 : Int) * 66728033871214640835679659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH5)) = q11EdgeS004G036082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 4 1 q11EdgeS004G036082F04LogH5 q11EdgeS004G036082F04LogH4 q11EdgeS004G036082F04LogH5_exact hBridge32
theorem q11EdgeS004G036082F04LogH3_exact : hsum (q11EdgeS004G036082F04LogY ^ 2) 3 3 = q11EdgeS004G036082F04LogH3 := by
  have hBridge1 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt2 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge6 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge8 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogH3 = N3.frac (408434094825667716304463048764921022238634057300855) (2833492139111434415075815539056964425693826114953997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F04LogH4 = N3.frac (7483889976996258584809972) (66728033871214640835679659) := rfl
  have hInt19 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66728033871214640835679659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (404784591301633487867973648436709203670546587850571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69663991305742936401121 : Int) * (7483889976996258584809972 : Int) * (404784591301633487867973648436709203670546587850571 : Int) = (521357646290604062355628618315974081155352778612 : Int) * 6066184897383149166879969 * 66728033871214640835679659 := rfl
  have hBridge23 : ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH4) = N3.frac (521357646290604062355628618315974081155352778612) (404784591301633487867973648436709203670546587850571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404784591301633487867973648436709203670546587850571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2833492139111434415075815539056964425693826114953997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 404784591301633487867973648436709203670546587850571 + (521357646290604062355628618315974081155352778612 : Int) * 7) * (2833492139111434415075815539056964425693826114953997 : Int) = (408434094825667716304463048764921022238634057300855 : Int) * 7 * 404784591301633487867973648436709203670546587850571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH4)) = N3.frac (408434094825667716304463048764921022238634057300855) (2833492139111434415075815539056964425693826114953997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2833492139111434415075815539056964425693826114953997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2833492139111434415075815539056964425693826114953997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (408434094825667716304463048764921022238634057300855 : Int) * 2833492139111434415075815539056964425693826114953997 = (408434094825667716304463048764921022238634057300855 : Int) * 2833492139111434415075815539056964425693826114953997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH4)) = q11EdgeS004G036082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 3 2 q11EdgeS004G036082F04LogH4 q11EdgeS004G036082F04LogH3 q11EdgeS004G036082F04LogH4_exact hBridge32
theorem q11EdgeS004G036082F04LogH2_exact : hsum (q11EdgeS004G036082F04LogY ^ 2) 2 4 = q11EdgeS004G036082F04LogH2 := by
  have hBridge1 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt2 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge6 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge8 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogH2 = N3.frac (17330752967286178110380219731261519011537551657718275835602542425010737078368) (85942436105658283006002143271735088015847666974813994135951617757332278930465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F04LogH3 = N3.frac (408434094825667716304463048764921022238634057300855) (2833492139111434415075815539056964425693826114953997) := rfl
  have hInt19 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2833492139111434415075815539056964425693826114953997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17188487221131656601200428654347017603169533394962798827190323551466455786093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69663991305742936401121 : Int) * (408434094825667716304463048764921022238634057300855 : Int) * (17188487221131656601200428654347017603169533394962798827190323551466455786093 : Int) = (28453149230904301835958215382900281673603652551095401682443774708856258455 : Int) * 6066184897383149166879969 * 2833492139111434415075815539056964425693826114953997 := rfl
  have hBridge23 : ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH3) = N3.frac (28453149230904301835958215382900281673603652551095401682443774708856258455) (17188487221131656601200428654347017603169533394962798827190323551466455786093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17188487221131656601200428654347017603169533394962798827190323551466455786093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85942436105658283006002143271735088015847666974813994135951617757332278930465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17188487221131656601200428654347017603169533394962798827190323551466455786093 + (28453149230904301835958215382900281673603652551095401682443774708856258455 : Int) * 5) * (85942436105658283006002143271735088015847666974813994135951617757332278930465 : Int) = (17330752967286178110380219731261519011537551657718275835602542425010737078368 : Int) * 5 * 17188487221131656601200428654347017603169533394962798827190323551466455786093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH3)) = N3.frac (17330752967286178110380219731261519011537551657718275835602542425010737078368) (85942436105658283006002143271735088015847666974813994135951617757332278930465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85942436105658283006002143271735088015847666974813994135951617757332278930465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85942436105658283006002143271735088015847666974813994135951617757332278930465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17330752967286178110380219731261519011537551657718275835602542425010737078368 : Int) * 85942436105658283006002143271735088015847666974813994135951617757332278930465 = (17330752967286178110380219731261519011537551657718275835602542425010737078368 : Int) * 85942436105658283006002143271735088015847666974813994135951617757332278930465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH3)) = q11EdgeS004G036082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 2 3 q11EdgeS004G036082F04LogH3 q11EdgeS004G036082F04LogH2 q11EdgeS004G036082F04LogH3_exact hBridge32
theorem q11EdgeS004G036082F04LogH1_exact : hsum (q11EdgeS004G036082F04LogY ^ 2) 1 5 = q11EdgeS004G036082F04LogH1 := by
  have hBridge1 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt2 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge6 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge8 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogH1 = N3.frac (174988232073521851377726408454891092963836707624808119287996156261978630009094184109446347909510835723) (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F04LogH2 = N3.frac (17330752967286178110380219731261519011537551657718275835602542425010737078368) (85942436105658283006002143271735088015847666974813994135951617757332278930465) := rfl
  have hInt19 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85942436105658283006002143271735088015847666974813994135951617757332278930465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69663991305742936401121 : Int) * (17330752967286178110380219731261519011537551657718275835602542425010737078368 : Int) * (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 : Int) = (1207329424035002908566441642614004385840932820075981733856339968403653334270864652615026276060050528 : Int) * 6066184897383149166879969 * 85942436105658283006002143271735088015847666974813994135951617757332278930465 := rfl
  have hBridge23 : ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH2) = N3.frac (1207329424035002908566441642614004385840932820075981733856339968403653334270864652615026276060050528) (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 + (1207329424035002908566441642614004385840932820075981733856339968403653334270864652615026276060050528 : Int) * 3) * (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 : Int) = (174988232073521851377726408454891092963836707624808119287996156261978630009094184109446347909510835723 : Int) * 3 * 521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH2)) = N3.frac (174988232073521851377726408454891092963836707624808119287996156261978630009094184109446347909510835723) (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174988232073521851377726408454891092963836707624808119287996156261978630009094184109446347909510835723 : Int) * 521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 = (174988232073521851377726408454891092963836707624808119287996156261978630009094184109446347909510835723 : Int) * 521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH2)) = q11EdgeS004G036082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 1 4 q11EdgeS004G036082F04LogH2 q11EdgeS004G036082F04LogH1 q11EdgeS004G036082F04LogH2_exact hBridge32
theorem q11EdgeS004G036082F04LogH0_exact : hsum (q11EdgeS004G036082F04LogY ^ 2) 0 6 = q11EdgeS004G036082F04LogH0 := by
  have hBridge1 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt2 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge6 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge8 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F04LogH0 = N3.frac (3174751639995562392663117596645458191107148647341328255278225761693340884273105777187867986392353427527735165943500952765822348) (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F04LogH1 = N3.frac (174988232073521851377726408454891092963836707624808119287996156261978630009094184109446347909510835723) (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585) := rfl
  have hInt19 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69663991305742936401121 : Int) * (174988232073521851377726408454891092963836707624808119287996156261978630009094184109446347909510835723 : Int) * (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 : Int) = (12190378677777153502480663457008732678431504734291011113335455464789904912318304864152105993775571642706084250574598664045483 : Int) * 6066184897383149166879969 * 521342707948460545407479900436831265733987324414196412662419448880724930024469958370493964900352355585 := rfl
  have hBridge23 : ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH1) = N3.frac (12190378677777153502480663457008732678431504734291011113335455464789904912318304864152105993775571642706084250574598664045483) (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 + (12190378677777153502480663457008732678431504734291011113335455464789904912318304864152105993775571642706084250574598664045483 : Int) * 1) * (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 : Int) = (3174751639995562392663117596645458191107148647341328255278225761693340884273105777187867986392353427527735165943500952765822348 : Int) * 1 * 3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH1)) = N3.frac (3174751639995562392663117596645458191107148647341328255278225761693340884273105777187867986392353427527735165943500952765822348) (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3174751639995562392663117596645458191107148647341328255278225761693340884273105777187867986392353427527735165943500952765822348 : Int) * 3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 = (3174751639995562392663117596645458191107148647341328255278225761693340884273105777187867986392353427527735165943500952765822348 : Int) * 3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F04LogY ^ 2) * q11EdgeS004G036082F04LogH1)) = q11EdgeS004G036082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 0 5 q11EdgeS004G036082F04LogH1 q11EdgeS004G036082F04LogH0 q11EdgeS004G036082F04LogH1_exact hBridge32
theorem q11EdgeS004G036082F04LogP0_exact : (q11EdgeS004G036082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F04LogP0 := by
  have hBridge1 : q11EdgeS004G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082F04LogP1_exact : (q11EdgeS004G036082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F04LogP1 := by
  have hBridge1 : q11EdgeS004G036082F04LogP1 = N3.frac (69663991305742936401121) (6066184897383149166879969) := rfl
  have hBridge2 : q11EdgeS004G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt4 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge8 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge10 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (69663991305742936401121 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 1 * 6066184897383149166879969 := rfl
  have hBridge15 : (q11EdgeS004G036082F04LogP0 * (q11EdgeS004G036082F04LogY ^ 2)) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69663991305742936401121 : Int) * 6066184897383149166879969 = (69663991305742936401121 : Int) * 6066184897383149166879969 := rfl
  have hBridge19 : (q11EdgeS004G036082F04LogP0 * (q11EdgeS004G036082F04LogY ^ 2)) = q11EdgeS004G036082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 0 q11EdgeS004G036082F04LogP0 q11EdgeS004G036082F04LogP1 q11EdgeS004G036082F04LogP0_exact hBridge19
theorem q11EdgeS004G036082F04LogP2_exact : (q11EdgeS004G036082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F04LogP2 := by
  have hBridge1 : q11EdgeS004G036082F04LogP2 = N3.frac (4853071684646627433001274627001920623410056641) (36798599209239407987997604403337200333686053440961) := rfl
  have hBridge2 : q11EdgeS004G036082F04LogP1 = N3.frac (69663991305742936401121) (6066184897383149166879969) := rfl
  have hBridge3 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt4 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge8 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge10 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge9.trans hBridge8
  have hInt11 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36798599209239407987997604403337200333686053440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69663991305742936401121 : Int) * (69663991305742936401121 : Int) * (36798599209239407987997604403337200333686053440961 : Int) = (4853071684646627433001274627001920623410056641 : Int) * 6066184897383149166879969 * 6066184897383149166879969 := rfl
  have hBridge15 : (q11EdgeS004G036082F04LogP1 * (q11EdgeS004G036082F04LogY ^ 2)) = N3.frac (4853071684646627433001274627001920623410056641) (36798599209239407987997604403337200333686053440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36798599209239407987997604403337200333686053440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36798599209239407987997604403337200333686053440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4853071684646627433001274627001920623410056641 : Int) * 36798599209239407987997604403337200333686053440961 = (4853071684646627433001274627001920623410056641 : Int) * 36798599209239407987997604403337200333686053440961 := rfl
  have hBridge19 : (q11EdgeS004G036082F04LogP1 * (q11EdgeS004G036082F04LogY ^ 2)) = q11EdgeS004G036082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 1 q11EdgeS004G036082F04LogP1 q11EdgeS004G036082F04LogP2 q11EdgeS004G036082F04LogP1_exact hBridge19
theorem q11EdgeS004G036082F04LogP3_exact : (q11EdgeS004G036082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F04LogP3 := by
  have hBridge1 : q11EdgeS004G036082F04LogP3 = N3.frac (338084343645369879101948859685082994046728943846092682728503305894561) (223227106767943592223382190316195033807396537596919465288186020148915010209) := rfl
  have hBridge2 : q11EdgeS004G036082F04LogP2 = N3.frac (4853071684646627433001274627001920623410056641) (36798599209239407987997604403337200333686053440961) := rfl
  have hBridge3 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt4 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge8 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge10 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge9.trans hBridge8
  have hInt11 : (36798599209239407987997604403337200333686053440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223227106767943592223382190316195033807396537596919465288186020148915010209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4853071684646627433001274627001920623410056641 : Int) * (69663991305742936401121 : Int) * (223227106767943592223382190316195033807396537596919465288186020148915010209 : Int) = (338084343645369879101948859685082994046728943846092682728503305894561 : Int) * 36798599209239407987997604403337200333686053440961 * 6066184897383149166879969 := rfl
  have hBridge15 : (q11EdgeS004G036082F04LogP2 * (q11EdgeS004G036082F04LogY ^ 2)) = N3.frac (338084343645369879101948859685082994046728943846092682728503305894561) (223227106767943592223382190316195033807396537596919465288186020148915010209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223227106767943592223382190316195033807396537596919465288186020148915010209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223227106767943592223382190316195033807396537596919465288186020148915010209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (338084343645369879101948859685082994046728943846092682728503305894561 : Int) * 223227106767943592223382190316195033807396537596919465288186020148915010209 = (338084343645369879101948859685082994046728943846092682728503305894561 : Int) * 223227106767943592223382190316195033807396537596919465288186020148915010209 := rfl
  have hBridge19 : (q11EdgeS004G036082F04LogP2 * (q11EdgeS004G036082F04LogY ^ 2)) = q11EdgeS004G036082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 2 q11EdgeS004G036082F04LogP2 q11EdgeS004G036082F04LogP3 q11EdgeS004G036082F04LogP2_exact hBridge19
theorem q11EdgeS004G036082F04LogP4_exact : (q11EdgeS004G036082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F04LogP4 := by
  have hBridge1 : q11EdgeS004G036082F04LogP4 = N3.frac (23552304776318854426810313093531183488746517272791310177465779375326579071600161134828202881) (1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521) := rfl
  have hBridge2 : q11EdgeS004G036082F04LogP3 = N3.frac (338084343645369879101948859685082994046728943846092682728503305894561) (223227106767943592223382190316195033807396537596919465288186020148915010209) := rfl
  have hBridge3 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt4 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge8 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge10 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge9.trans hBridge8
  have hInt11 : (223227106767943592223382190316195033807396537596919465288186020148915010209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338084343645369879101948859685082994046728943846092682728503305894561 : Int) * (69663991305742936401121 : Int) * (1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521 : Int) = (23552304776318854426810313093531183488746517272791310177465779375326579071600161134828202881 : Int) * 223227106767943592223382190316195033807396537596919465288186020148915010209 * 6066184897383149166879969 := rfl
  have hBridge15 : (q11EdgeS004G036082F04LogP3 * (q11EdgeS004G036082F04LogY ^ 2)) = N3.frac (23552304776318854426810313093531183488746517272791310177465779375326579071600161134828202881) (1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23552304776318854426810313093531183488746517272791310177465779375326579071600161134828202881 : Int) * 1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521 = (23552304776318854426810313093531183488746517272791310177465779375326579071600161134828202881 : Int) * 1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521 := rfl
  have hBridge19 : (q11EdgeS004G036082F04LogP3 * (q11EdgeS004G036082F04LogY ^ 2)) = q11EdgeS004G036082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 3 q11EdgeS004G036082F04LogP3 q11EdgeS004G036082F04LogP4 q11EdgeS004G036082F04LogP3_exact hBridge19
theorem q11EdgeS004G036082F04LogP5_exact : (q11EdgeS004G036082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F04LogP5 := by
  have hBridge1 : q11EdgeS004G036082F04LogP5 = N3.frac (1640747555167684509245497678846315971611432226367483380028604301135127981940587113892781919262952910004022183829601) (8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849) := rfl
  have hBridge2 : q11EdgeS004G036082F04LogP4 = N3.frac (23552304776318854426810313093531183488746517272791310177465779375326579071600161134828202881) (1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521) := rfl
  have hBridge3 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt4 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge8 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge10 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge9.trans hBridge8
  have hInt11 : (1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23552304776318854426810313093531183488746517272791310177465779375326579071600161134828202881 : Int) * (69663991305742936401121 : Int) * (8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849 : Int) = (1640747555167684509245497678846315971611432226367483380028604301135127981940587113892781919262952910004022183829601 : Int) * 1354136903762235182876571169965795495412954089387523149772518049040843974089532359403880428312603521 * 6066184897383149166879969 := rfl
  have hBridge15 : (q11EdgeS004G036082F04LogP4 * (q11EdgeS004G036082F04LogY ^ 2)) = N3.frac (1640747555167684509245497678846315971611432226367483380028604301135127981940587113892781919262952910004022183829601) (8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1640747555167684509245497678846315971611432226367483380028604301135127981940587113892781919262952910004022183829601 : Int) * 8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849 = (1640747555167684509245497678846315971611432226367483380028604301135127981940587113892781919262952910004022183829601 : Int) * 8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849 := rfl
  have hBridge19 : (q11EdgeS004G036082F04LogP4 * (q11EdgeS004G036082F04LogY ^ 2)) = q11EdgeS004G036082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 4 q11EdgeS004G036082F04LogP4 q11EdgeS004G036082F04LogP5 q11EdgeS004G036082F04LogP4_exact hBridge19
theorem q11EdgeS004G036082F04LogP6_exact : (q11EdgeS004G036082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F04LogP6 := by
  have hBridge1 : q11EdgeS004G036082F04LogP6 = N3.frac (114301023418120552552845901344525029374216082495459373782322559390739389409493171046836487597832855070900766349154118104508315848449382721) (49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681) := rfl
  have hBridge2 : q11EdgeS004G036082F04LogP5 = N3.frac (1640747555167684509245497678846315971611432226367483380028604301135127981940587113892781919262952910004022183829601) (8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849) := rfl
  have hBridge3 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hInt4 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge8 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge10 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge9.trans hBridge8
  have hInt11 : (8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1640747555167684509245497678846315971611432226367483380028604301135127981940587113892781919262952910004022183829601 : Int) * (69663991305742936401121 : Int) * (49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681 : Int) = (114301023418120552552845901344525029374216082495459373782322559390739389409493171046836487597832855070900766349154118104508315848449382721 : Int) * 8214444834591649971845810216073894697217447123654642192636078717476755790547499928113547741295007417883192419981626893770849 * 6066184897383149166879969 := rfl
  have hBridge15 : (q11EdgeS004G036082F04LogP5 * (q11EdgeS004G036082F04LogY ^ 2)) = N3.frac (114301023418120552552845901344525029374216082495459373782322559390739389409493171046836487597832855070900766349154118104508315848449382721) (49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114301023418120552552845901344525029374216082495459373782322559390739389409493171046836487597832855070900766349154118104508315848449382721 : Int) * 49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681 = (114301023418120552552845901344525029374216082495459373782322559390739389409493171046836487597832855070900766349154118104508315848449382721 : Int) * 49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681 := rfl
  have hBridge19 : (q11EdgeS004G036082F04LogP5 * (q11EdgeS004G036082F04LogY ^ 2)) = q11EdgeS004G036082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04LogY ^ 2) 5 q11EdgeS004G036082F04LogP5 q11EdgeS004G036082F04LogP6 q11EdgeS004G036082F04LogP5_exact hBridge19
def q11EdgeS004G036082F04LogPositive : QI := ⟨((1011795003761 : Rat) / 274877906944), ((4047180015047 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082F04LogPositive_exact : logPos q11EdgeS004G036082F04LogArgument q11EdgeS004G036082F04LogK = q11EdgeS004G036082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082F04LogArgument q11EdgeS004G036082F04LogK q11EdgeS004G036082F04LogDown q11EdgeS004G036082F04LogUp q11EdgeS004G036082F04LogY q11EdgeS004G036082F04LogH0 q11EdgeS004G036082F04LogP6 q11EdgeS004G036082F04LogPositive
    q11EdgeS004G036082F04LogDown_exact q11EdgeS004G036082F04LogUp_exact q11EdgeS004G036082F04LogY_exact q11EdgeS004G036082F04LogH0_exact q11EdgeS004G036082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F04LogDown = N3.frac (1363450998287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082F04LogUp = N3.frac (85215687393) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G036082F04LogY = N3.frac (263939370511) (2462962626063) := rfl
  have hBridge7 : q11EdgeS004G036082F04LogH0 = N3.frac (3174751639995562392663117596645458191107148647341328255278225761693340884273105777187867986392353427527735165943500952765822348) (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865) := rfl
  have hBridge8 : q11EdgeS004G036082F04LogP6 = N3.frac (114301023418120552552845901344525029374216082495459373782322559390739389409493171046836487597832855070900766349154118104508315848449382721) (49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1363450998287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1363450998286 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2462962626063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2462962626062 rfl
  have hInt15 : (0 : Int) * 2462962626063 ≤ (263939370511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263939370511 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G036082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (263939370511 : Int) * (3174751639995562392663117596645458191107148647341328255278225761693340884273105777187867986392353427527735165943500952765822348 : Int) * (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 : Int) = (837941949389193628752928263345369440207989552131375313452752820706283890415583638637883300114566877525503678692645766864539894926375979828 : Int) * 2462962626063 * 3162561261317785239160636933188449458428717142607037244164890306228550979360787472323715880398577855885029081692926354101776865 := rfl
  have hBridge21 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0) = N3.frac (837941949389193628752928263345369440207989552131375313452752820706283890415583638637883300114566877525503678692645766864539894926375979828) (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (837941949389193628752928263345369440207989552131375313452752820706283890415583638637883300114566877525503678692645766864539894926375979828 : Int) * (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 : Int) = (1675883898778387257505856526690738880415979104262750626905505641412567780831167277275766600229133755051007357385291533729079789852751959656 : Int) * 1 * 7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) = N3.frac (1675883898778387257505856526690738880415979104262750626905505641412567780831167277275766600229133755051007357385291533729079789852751959656) (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (122730268009683157619187911453878254840158256256803360543324465122789640272704921539609832129012431328720117729496951568872263748794943453151512842670701322397903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (263939370511 : Int) * (114301023418120552552845901344525029374216082495459373782322559390739389409493171046836487597832855070900766349154118104508315848449382721 : Int) * (122730268009683157619187911453878254840158256256803360543324465122789640272704921539609832129012431328720117729496951568872263748794943453151512842670701322397903 : Int) = (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431 : Int) * 2462962626063 * 49830341195986887916276784589403191947187043984048898341801060089352802662899885583504237606426295954486505912722811124122484612957836625546574223681 := rfl
  have hBridge31 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) = N3.frac (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431) (122730268009683157619187911453878254840158256256803360543324465122789640272704921539609832129012431328720117729496951568872263748794943453151512842670701322397903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2462962626063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (263939370511 : Int) * (263939370511 : Int) * (6066184897383149166879969 : Int) = (69663991305742936401121 : Int) * 2462962626063 * 2462962626063 := rfl
  have hBridge36 : (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) = N3.frac (69663991305742936401121) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G036082F04LogY ^ 2) = (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogY) := pow_two q11EdgeS004G036082F04LogY
  have hBridge38 : (q11EdgeS004G036082F04LogY ^ 2) = N3.frac (69663991305742936401121) (6066184897383149166879969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6066184897383149166879969 - (69663991305742936401121 : Int) * 1) * (6066184897383149166879969 : Int) = (5996520906077406230478848 : Int) * 1 * 6066184897383149166879969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2)) = N3.frac (5996520906077406230478848) (6066184897383149166879969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (122730268009683157619187911453878254840158256256803360543324465122789640272704921539609832129012431328720117729496951568872263748794943453151512842670701322397903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6066184897383149166879969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (121320835150611166014826977873081309925226181407377209564441865513785668786310748902402973054959378815513799374729387348028895632440279526216678853054306216574976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5996520906077406230478848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431 : Int) * 6066184897383149166879969 * (121320835150611166014826977873081309925226181407377209564441865513785668786310748902402973054959378815513799374729387348028895632440279526216678853054306216574976 : Int) = (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431 : Int) * 122730268009683157619187911453878254840158256256803360543324465122789640272704921539609832129012431328720117729496951568872263748794943453151512842670701322397903 * (5996520906077406230478848 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))) = N3.frac (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431) (121320835150611166014826977873081309925226181407377209564441865513785668786310748902402973054959378815513799374729387348028895632440279526216678853054306216574976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (121320835150611166014826977873081309925226181407377209564441865513785668786310748902402973054959378815513799374729387348028895632440279526216678853054306216574976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431 : Int) * (60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488 : Int) = (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431 : Int) * 1 * 121320835150611166014826977873081309925226181407377209564441865513785668786310748902402973054959378815513799374729387348028895632440279526216678853054306216574976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2)))) = N3.frac (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431) (60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G036082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G036082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G036082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G036082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((85215687393 : Int) * 1099511627776 - (1363450998287 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G036082F04LogUp - q11EdgeS004G036082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1363450998287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1363450998287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1363450998287 : Int) = (1 : Int) * 1099511627776 * (1363450998287 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G036082F04LogUp - q11EdgeS004G036082F04LogDown) / q11EdgeS004G036082F04LogDown) = N3.frac (1) (1363450998287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1112107655547269021802580630503245340981239996234291087674050433876368630541181864938693919670460972475543160935019384023598209964035895656986222819664473651937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1675883898778387257505856526690738880415979104262750626905505641412567780831167277275766600229133755051007357385291533729079789852751959656 : Int) * 60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488 - (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431 : Int) * 7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495) * (1112107655547269021802580630503245340981239996234291087674050433876368630541181864938693919670460972475543160935019384023598209964035895656986222819664473651937280 : Int) = (239273162741901931666471502468473833508655882581504630633103357335637035106330580918209472603989403408611198049623014898298039508844399415223602160889443733219629 : Int) * 7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 * 60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) = N3.frac (239273162741901931666471502468473833508655882581504630633103357335637035106330580918209472603989403408611198049623014898298039508844399415223602160889443733219629) (1112107655547269021802580630503245340981239996234291087674050433876368630541181864938693919670460972475543160935019384023598209964035895656986222819664473651937280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G036082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1112107655547269021802580630503245340981239996234291087674050433876368630541181864938693919670460972475543160935019384023598209964035895656986222819664473651937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21211770163483982502032864198746592349648284840284177545052536656882641421149861620687368768128604363928664416027438812705959510117261803760265785592355225600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((239273162741901931666471502468473833508655882581504630633103357335637035106330580918209472603989403408611198049623014898298039508844399415223602160889443733219629 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1112107655547269021802580630503245340981239996234291087674050433876368630541181864938693919670460972475543160935019384023598209964035895656986222819664473651937280) * (21211770163483982502032864198746592349648284840284177545052536656882641421149861620687368768128604363928664416027438812705959510117261803760265785592355225600000000000000000000 : Int) = (78078166815767357901338728917334192837452580803653193753315689735374492355338528755738553366421747554677525757614153668961660061776610229917371760771355079568069730761228963001 : Int) * 1112107655547269021802580630503245340981239996234291087674050433876368630541181864938693919670460972475543160935019384023598209964035895656986222819664473651937280 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) + ((q11EdgeS004G036082F04LogK : Rat) * L2.lo)) = N3.frac (78078166815767357901338728917334192837452580803653193753315689735374492355338528755738553366421747554677525757614153668961660061776610229917371760771355079568069730761228963001) (21211770163483982502032864198746592349648284840284177545052536656882641421149861620687368768128604363928664416027438812705959510117261803760265785592355225600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1675883898778387257505856526690738880415979104262750626905505641412567780831167277275766600229133755051007357385291533729079789852751959656 : Int) * 60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488 + (30168540169741808191509641262460344789314377067943993131880473465146166123594127573655273434518262295207442543943229569827273396204494950827260340431 : Int) * 7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495) * (3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840 : Int) = (717819488229024334418086106306487561064838285671338473376783911251417957400157821028223771845070290303630603001341863374727873779214198319253300927259329837106297 : Int) * 7789270189260365912610140846865530157790743323247654116952404752013004165593715625962051197620777343061151186053535250869772578994859432495 * 60660417575305583007413488936540654962613090703688604782220932756892834393155374451201486527479689407756899687364693674014447816220139763108339426527153108287488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) = N3.frac (717819488229024334418086106306487561064838285671338473376783911251417957400157821028223771845070290303630603001341863374727873779214198319253300927259329837106297) (3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1363450998287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((717819488229024334418086106306487561064838285671338473376783911251417957400157821028223771845070290303630603001341863374727873779214198319253300927259329837106297 : Int) * 1363450998287 + (1 : Int) * 3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840) * (3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840 : Int) = (717819488231471303888080602454503378129815927445960678610877920371676176378787368406175718965463885068859137617006899580238203942975118367289177338847582705386617 : Int) * 3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840 * 1363450998287 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) + ((q11EdgeS004G036082F04LogUp - q11EdgeS004G036082F04LogDown) / q11EdgeS004G036082F04LogDown)) = N3.frac (717819488231471303888080602454503378129815927445960678610877920371676176378787368406175718965463885068859137617006899580238203942975118367289177338847582705386617) (3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G036082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (63635310490451947506098592596239777048944854520852532635157609970647924263449584862062106304385813091785993248082316438117878530351785411280797356777065676800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((717819488231471303888080602454503378129815927445960678610877920371676176378787368406175718965463885068859137617006899580238203942975118367289177338847582705386617 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840) * (63635310490451947506098592596239777048944854520852532635157609970647924263449584862062106304385813091785993248082316438117878530351785411280797356777065676800000000000000000000 : Int) = (234234500447412042059297019231141733193198940171713126388317095762296409450027930287290367714385432384512656013214065344052285804197079432465516008739995070029406857351263623637 : Int) * 3336322966641807065407741891509736022943719988702873263022151301629105891623545594816081759011382917426629482805058152070794629892107686970958668458993420955811840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) + ((q11EdgeS004G036082F04LogUp - q11EdgeS004G036082F04LogDown) / q11EdgeS004G036082F04LogDown)) + ((q11EdgeS004G036082F04LogK : Rat) * L2.hi)) = N3.frac (234234500447412042059297019231141733193198940171713126388317095762296409450027930287290367714385432384512656013214065344052285804197079432465516008739995070029406857351263623637) (63635310490451947506098592596239777048944854520852532635157609970647924263449584862062106304385813091785993248082316438117878530351785411280797356777065676800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21211770163483982502032864198746592349648284840284177545052536656882641421149861620687368768128604363928664416027438812705959510117261803760265785592355225600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4047180015044 : Int) * 21211770163483982502032864198746592349648284840284177545052536656882641421149861620687368768128604363928664416027438812705959510117261803760265785592355225600000000000000000000 ≤ (78078166815767357901338728917334192837452580803653193753315689735374492355338528755738553366421747554677525757614153668961660061776610229917371760771355079568069730761228963001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11459746597320952983277877697286548626778497068356723369132605576179461959057360378319477038497806317748437972542793754334935233383980762341184493974334737152916699465987915776 rfl
  have hInt114 : (78078166815767357901338728917334192837452580803653193753315689735374492355338528755738553366421747554677525757614153668961660061776610229917371760771355079568069730761228963001 : Int) * 1099511627776 < ((4047180015044 : Int)+1) * 21211770163483982502032864198746592349648284840284177545052536656882641421149861620687368768128604363928664416027438812705959510117261803760265785592355225600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9752023566163029518754986501460043722869787771927454175919931080703179462092501242367891729630798046180226443484645058371024276733281041419081291618020488447083300534012084223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) + ((q11EdgeS004G036082F04LogK : Rat) * L2.lo))) = N3.frac (4047180015044) 1099511627776 := root129_rdn_cert (4047180015044 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (63635310490451947506098592596239777048944854520852532635157609970647924263449584862062106304385813091785993248082316438117878530351785411280797356777065676800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4047180015047 : Int)-1) * 63635310490451947506098592596239777048944854520852532635157609970647924263449584862062106304385813091785993248082316438117878530351785411280797356777065676800000000000000000000 < (234234500447412042059297019231141733193198940171713126388317095762296409450027930287290367714385432384512656013214065344052285804197079432465516008739995070029406857351263623637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28020104129736568688297974247735202670102394620167881263130983283839228939914302438896927953715612776307699308909486235568770994949023225616926303094072781264498635614099341311 rfl
  have hInt118 : (234234500447412042059297019231141733193198940171713126388317095762296409450027930287290367714385432384512656013214065344052285804197079432465516008739995070029406857351263623637 : Int) * 1099511627776 ≤ (4047180015047 : Int) * 63635310490451947506098592596239777048944854520852532635157609970647924263449584862062106304385813091785993248082316438117878530351785411280797356777065676800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35615206360715378817800618348504574378842459900684651372026626686808695323535282423165178350670200315478293939172830202549107535402762185663871053682992895535501364385900658688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) + ((q11EdgeS004G036082F04LogUp - q11EdgeS004G036082F04LogDown) / q11EdgeS004G036082F04LogDown)) + ((q11EdgeS004G036082F04LogK : Rat) * L2.hi))) = N3.frac (4047180015047) 1099511627776 := root129_rup_cert (4047180015047 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G036082F04LogPositive.lo = N3.frac (1011795003761) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G036082F04LogPositive.hi = N3.frac (4047180015047) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4047180015044 : Int) * 274877906944 = (1011795003761 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) + ((q11EdgeS004G036082F04LogK : Rat) * L2.lo))) = q11EdgeS004G036082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4047180015047 : Int) * 1099511627776 = (4047180015047 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082F04LogY * q11EdgeS004G036082F04LogP6) / ((1 : Rat) - (q11EdgeS004G036082F04LogY ^ 2))))) + ((q11EdgeS004G036082F04LogUp - q11EdgeS004G036082F04LogDown) / q11EdgeS004G036082F04LogDown)) + ((q11EdgeS004G036082F04LogK : Rat) * L2.hi))) = q11EdgeS004G036082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G036082F04LogValue : QI := ⟨((1011795003761 : Rat) / 274877906944), ((4047180015047 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082F04LogValue_exact : logI q11EdgeS004G036082F04LogArgument = q11EdgeS004G036082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082F04LogArgument q11EdgeS004G036082F04LogK q11EdgeS004G036082F04LogPositive q11EdgeS004G036082F04LogValue q11EdgeS004G036082F04LogK_exact q11EdgeS004G036082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F04LogArgument = N3.frac (1691857243518464782134341060190881) (42635761986558428646282376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42635761986558428646282376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42635761986558428646282376562499 rfl
  have hInt7 : (0 : Int) * 42635761986558428646282376562500 < (1691857243518464782134341060190881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1691857243518464782134341060190880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F04LogPositive.lo = N3.frac (1011795003761) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G036082F04LogPositive.hi = N3.frac (4047180015047) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G036082F04LogValue.lo = N3.frac (1011795003761) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G036082F04LogValue.hi = N3.frac (4047180015047) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1011795003761 : Int) * 274877906944 = (1011795003761 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G036082F04LogPositive.lo = q11EdgeS004G036082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4047180015047 : Int) * 1099511627776 = (4047180015047 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G036082F04LogPositive.hi = q11EdgeS004G036082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082F04AtanMagnitude : Rat := ((40593301453990609 : Rat) / 6636348437500000)
def q11EdgeS004G036082F04AtanReduced : Rat := ((6636348437500000 : Rat) / 40593301453990609)
def q11EdgeS004G036082F04AtanRatio : Rat := ((-14047907703990609 : Rat) / 169009554253462436)
def q11EdgeS004G036082F04AtanDown : Rat := ((-45695161835 : Rat) / 549755813888)
def q11EdgeS004G036082F04AtanUp : Rat := ((-91390323669 : Rat) / 1099511627776)
def q11EdgeS004G036082F04AtanIndex : Nat := 1
theorem q11EdgeS004G036082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082F04AtanArgument = q11EdgeS004G036082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082F04AtanArgument = N3.frac (40593301453990609) (6636348437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (0 : Int) * 6636348437500000 ≤ (40593301453990609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40593301453990609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082F04AtanMagnitude = N3.frac (40593301453990609) (6636348437500000) := rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (40593301453990609 : Int) * 6636348437500000 = (40593301453990609 : Int) * 6636348437500000 := rfl
  have hBridge11 : q11EdgeS004G036082F04AtanArgument = q11EdgeS004G036082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082F04AtanMagnitude = q11EdgeS004G036082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G036082F04AtanMagnitude = N3.frac (40593301453990609) (6636348437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (1 : Int) * 6636348437500000 < (40593301453990609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33956953016490608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6636348437500000 * (40593301453990609 : Int) = (6636348437500000 : Int) * 1 * (40593301453990609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082F04AtanMagnitude) = N3.frac (6636348437500000) (40593301453990609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082F04AtanReduced = N3.frac (6636348437500000) (40593301453990609) := rfl
  have hInt14 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6636348437500000 : Int) * 40593301453990609 = (6636348437500000 : Int) * 40593301453990609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082F04AtanMagnitude) = q11EdgeS004G036082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082F04AtanIndex_exact : atIdx q11EdgeS004G036082F04AtanReduced = q11EdgeS004G036082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G036082F04AtanReduced = N3.frac (6636348437500000) (40593301453990609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (40593301453990609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40593301453990608 rfl
  have hInt12 : (1 : Int) * 40593301453990609 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12497486046009391 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (40593301453990609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40593301453990608 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6636348437500000 : Int) * 8 < (3 : Int) * 40593301453990609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68689116861971826 rfl
  have hBridge25 : q11EdgeS004G036082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G036082F04AtanIndex]
theorem q11EdgeS004G036082F04AtanRatio_exact : (q11EdgeS004G036082F04AtanReduced - (q11EdgeS004G036082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082F04AtanReduced * ((q11EdgeS004G036082F04AtanIndex : Rat) / 4)) = q11EdgeS004G036082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G036082F04AtanReduced = N3.frac (6636348437500000) (40593301453990609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G036082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G036082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162373205815962436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6636348437500000 : Int) * 4 - (1 : Int) * 40593301453990609) * (162373205815962436 : Int) = (-14047907703990609 : Int) * 40593301453990609 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082F04AtanReduced - ((q11EdgeS004G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14047907703990609) (162373205815962436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6636348437500000 : Int) * (1 : Int) * (40593301453990609 : Int) = (1659087109375000 : Int) * 40593301453990609 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082F04AtanReduced * ((q11EdgeS004G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1659087109375000) (40593301453990609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 40593301453990609 + (1659087109375000 : Int) * 1) * (40593301453990609 : Int) = (42252388563365609 : Int) * 1 * 40593301453990609 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082F04AtanReduced * ((q11EdgeS004G036082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (42252388563365609) (40593301453990609) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (162373205815962436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40593301453990609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169009554253462436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42252388563365609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-14047907703990609 : Int) * 40593301453990609 * (169009554253462436 : Int) = (-14047907703990609 : Int) * 162373205815962436 * (42252388563365609 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082F04AtanReduced - ((q11EdgeS004G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F04AtanReduced * ((q11EdgeS004G036082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-14047907703990609) (169009554253462436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082F04AtanRatio = N3.frac (-14047907703990609) (169009554253462436) := rfl
  have hInt35 : (169009554253462436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (169009554253462436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-14047907703990609 : Int) * 169009554253462436 = (-14047907703990609 : Int) * 169009554253462436 := rfl
  have hBridge38 : ((q11EdgeS004G036082F04AtanReduced - ((q11EdgeS004G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F04AtanReduced * ((q11EdgeS004G036082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082F04AtanDown_exact : rdn q11EdgeS004G036082F04AtanRatio = q11EdgeS004G036082F04AtanDown := by
  have hBridge1 : q11EdgeS004G036082F04AtanRatio = N3.frac (-14047907703990609) (169009554253462436) := rfl
  have hInt2 : 0 < (169009554253462436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-91390323670 : Int) * 169009554253462436 ≤ (-14047907703990609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84631971619104536 rfl
  have hInt4 : (-14047907703990609 : Int) * 1099511627776 < ((-91390323670 : Int)+1) * 169009554253462436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84377582634357899 rfl
  have hBridge5 : (rdn q11EdgeS004G036082F04AtanRatio) = N3.frac (-91390323670) 1099511627776 := root129_rdn_cert (-91390323670 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-91390323670 : Int) * 549755813888 = (-45695161835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082F04AtanRatio) = q11EdgeS004G036082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082F04AtanUp_exact : rup q11EdgeS004G036082F04AtanRatio = q11EdgeS004G036082F04AtanUp := by
  have hBridge1 : q11EdgeS004G036082F04AtanRatio = N3.frac (-14047907703990609) (169009554253462436) := rfl
  have hInt2 : 0 < (169009554253462436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-91390323669 : Int)-1) * 169009554253462436 < (-14047907703990609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84631971619104535 rfl
  have hInt4 : (-14047907703990609 : Int) * 1099511627776 ≤ (-91390323669 : Int) * 169009554253462436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84377582634357900 rfl
  have hBridge5 : (rup q11EdgeS004G036082F04AtanRatio) = N3.frac (-91390323669) 1099511627776 := root129_rup_cert (-91390323669 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F04AtanUp = N3.frac (-91390323669) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-91390323669 : Int) * 1099511627776 = (-91390323669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082F04AtanRatio) = q11EdgeS004G036082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082F04AtanH0 : Rat := ((1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G036082F04AtanH1 : Rat := ((1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G036082F04AtanH2 : Rat := ((19037733810793935289309099018261175051585849827072910112150057983557314637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G036082F04AtanH3 : Rat := ((8994723380297979467687564084323905357593866628239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G036082F04AtanH4 : Rat := ((3305753573604088665336959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G036082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F04AtanP1 : Rat := ((2088047815126840567225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G036082F04AtanP2 : Rat := ((4359943678255972563511132256243959744200625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G036082F04AtanP3 : Rat := ((9103770871458464251158408894526009603810051854818848179199515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G036082F04AtanP4 : Rat := ((19009108877564219604109151079735917261414758706154257659816163102510434383320250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G036082F04AtanP5 : Rat := ((39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G036082F04AtanP6 : Rat := ((82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G036082F04AtanH6_exact : hsum (-q11EdgeS004G036082F04AtanDown ^ 2) 6 0 = q11EdgeS004G036082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge8 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (-2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082F04AtanH5_exact : hsum (-q11EdgeS004G036082F04AtanDown ^ 2) 5 1 = q11EdgeS004G036082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge8 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (-2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2088047815126840567225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH6)) = q11EdgeS004G036082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F04AtanDown ^ 2) 5 0 q11EdgeS004G036082F04AtanH6 q11EdgeS004G036082F04AtanH5 q11EdgeS004G036082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0fa0c72c84328493 : q11EdgeS004G036082F04AtanH4 = N3.frac (3305753573604088665336959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanH4_exact : hsum (-q11EdgeS004G036082F04AtanDown ^ 2) 4 2 = q11EdgeS004G036082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge8 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (-2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F04AtanH4 = N3.frac (3305753573604088665336959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0fa0c72c84328493
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2088047815126840567225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2088047815126840567225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH5) = N3.frac (-2088047815126840567225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2088047815126840567225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305753573604088665336959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH5)) = N3.frac (3305753573604088665336959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305753573604088665336959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305753573604088665336959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH5)) = q11EdgeS004G036082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F04AtanDown ^ 2) 4 1 q11EdgeS004G036082F04AtanH5 q11EdgeS004G036082F04AtanH4 q11EdgeS004G036082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67fe9a590e88ac76 : q11EdgeS004G036082F04AtanH3 = N3.frac (8994723380297979467687564084323905357593866628239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanH3_exact : hsum (-q11EdgeS004G036082F04AtanDown ^ 2) 3 3 = q11EdgeS004G036082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge8 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (-2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F04AtanH3 = N3.frac (8994723380297979467687564084323905357593866628239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67fe9a590e88ac76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F04AtanH4 = N3.frac (3305753573604088665336959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0fa0c72c84328493
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2088047815126840567225 : Int) * (3305753573604088665336959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6902571526711762671105116872585118075316568775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH4) = N3.frac (-6902571526711762671105116872585118075316568775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6902571526711762671105116872585118075316568775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8994723380297979467687564084323905357593866628239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH4)) = N3.frac (8994723380297979467687564084323905357593866628239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8994723380297979467687564084323905357593866628239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8994723380297979467687564084323905357593866628239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH4)) = q11EdgeS004G036082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F04AtanDown ^ 2) 3 2 q11EdgeS004G036082F04AtanH4 q11EdgeS004G036082F04AtanH3 q11EdgeS004G036082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a207fd3f5ce12994 : q11EdgeS004G036082F04AtanH2 = N3.frac (19037733810793935289309099018261175051585849827072910112150057983557314637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanH2_exact : hsum (-q11EdgeS004G036082F04AtanDown ^ 2) 2 4 = q11EdgeS004G036082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge8 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (-2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F04AtanH2 = N3.frac (19037733810793935289309099018261175051585849827072910112150057983557314637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a207fd3f5ce12994
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F04AtanH3 = N3.frac (8994723380297979467687564084323905357593866628239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67fe9a590e88ac76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2088047815126840567225 : Int) * (8994723380297979467687564084323905357593866628239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18781412501901505892008846394147900521724848756680283752091832962866775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH3) = N3.frac (-18781412501901505892008846394147900521724848756680283752091832962866775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18781412501901505892008846394147900521724848756680283752091832962866775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19037733810793935289309099018261175051585849827072910112150057983557314637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH3)) = N3.frac (19037733810793935289309099018261175051585849827072910112150057983557314637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19037733810793935289309099018261175051585849827072910112150057983557314637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19037733810793935289309099018261175051585849827072910112150057983557314637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH3)) = q11EdgeS004G036082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F04AtanDown ^ 2) 2 3 q11EdgeS004G036082F04AtanH3 q11EdgeS004G036082F04AtanH2 q11EdgeS004G036082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_634339c29f3689ef : q11EdgeS004G036082F04AtanH1 = N3.frac (1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanH1_exact : hsum (-q11EdgeS004G036082F04AtanDown ^ 2) 1 5 = q11EdgeS004G036082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge8 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (-2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F04AtanH1 = N3.frac (1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_634339c29f3689ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F04AtanH2 = N3.frac (19037733810793935289309099018261175051585849827072910112150057983557314637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a207fd3f5ce12994
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2088047815126840567225 : Int) * (19037733810793935289309099018261175051585849827072910112150057983557314637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-7950339697718931390266584128876960452725256818615177126643185920949341694801283533370974994465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH2) = N3.frac (-7950339697718931390266584128876960452725256818615177126643185920949341694801283533370974994465) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-7950339697718931390266584128876960452725256818615177126643185920949341694801283533370974994465 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH2)) = N3.frac (1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH2)) = q11EdgeS004G036082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F04AtanDown ^ 2) 1 4 q11EdgeS004G036082F04AtanH2 q11EdgeS004G036082F04AtanH1 q11EdgeS004G036082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a76106ed58e193f : q11EdgeS004G036082F04AtanH0 = N3.frac (1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanH0_exact : hsum (-q11EdgeS004G036082F04AtanDown ^ 2) 0 6 = q11EdgeS004G036082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge8 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (-2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F04AtanH0 = N3.frac (1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a76106ed58e193f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F04AtanH1 = N3.frac (1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_634339c29f3689ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2088047815126840567225 : Int) * (1919444212246539775770866283547554830458308902026645720755257639887381738990073587776411220639711 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-4007891293639247012747041680720943303365966891428907276849442560013620120613453746539353990316282281482260570600071975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH1) = N3.frac (-4007891293639247012747041680720943303365966891428907276849442560013620120613453746539353990316282281482260570600071975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-4007891293639247012747041680720943303365966891428907276849442560013620120613453746539353990316282281482260570600071975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH1)) = N3.frac (1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F04AtanDown ^ 2)) * q11EdgeS004G036082F04AtanH1)) = q11EdgeS004G036082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F04AtanDown ^ 2) 0 5 q11EdgeS004G036082F04AtanH1 q11EdgeS004G036082F04AtanH0 q11EdgeS004G036082F04AtanH1_exact hBridge33
theorem q11EdgeS004G036082F04AtanP0_exact : (q11EdgeS004G036082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_417d08eae5fc118f : q11EdgeS004G036082F04AtanP1 = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanP1_exact : (q11EdgeS004G036082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G036082F04AtanP1 = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_417d08eae5fc118f
  have hBridge2 : q11EdgeS004G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge10 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2088047815126840567225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F04AtanP0 * (q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2088047815126840567225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2088047815126840567225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F04AtanP0 * (q11EdgeS004G036082F04AtanDown ^ 2)) = q11EdgeS004G036082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04AtanDown ^ 2) 0 q11EdgeS004G036082F04AtanP0 q11EdgeS004G036082F04AtanP1 q11EdgeS004G036082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1e04180c8d0f3417 : q11EdgeS004G036082F04AtanP2 = N3.frac (4359943678255972563511132256243959744200625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanP2_exact : (q11EdgeS004G036082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G036082F04AtanP2 = N3.frac (4359943678255972563511132256243959744200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1e04180c8d0f3417
  have hBridge2 : q11EdgeS004G036082F04AtanP1 = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_417d08eae5fc118f
  have hBridge3 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge10 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2088047815126840567225 : Int) * (2088047815126840567225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4359943678255972563511132256243959744200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F04AtanP1 * (q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (4359943678255972563511132256243959744200625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4359943678255972563511132256243959744200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4359943678255972563511132256243959744200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F04AtanP1 * (q11EdgeS004G036082F04AtanDown ^ 2)) = q11EdgeS004G036082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04AtanDown ^ 2) 1 q11EdgeS004G036082F04AtanP1 q11EdgeS004G036082F04AtanP2 q11EdgeS004G036082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_14509ac1615ac4d2 : q11EdgeS004G036082F04AtanP3 = N3.frac (9103770871458464251158408894526009603810051854818848179199515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanP3_exact : (q11EdgeS004G036082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G036082F04AtanP3 = N3.frac (9103770871458464251158408894526009603810051854818848179199515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_14509ac1615ac4d2
  have hBridge2 : q11EdgeS004G036082F04AtanP2 = N3.frac (4359943678255972563511132256243959744200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1e04180c8d0f3417
  have hBridge3 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge10 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4359943678255972563511132256243959744200625 : Int) * (2088047815126840567225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9103770871458464251158408894526009603810051854818848179199515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F04AtanP2 * (q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (9103770871458464251158408894526009603810051854818848179199515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9103770871458464251158408894526009603810051854818848179199515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9103770871458464251158408894526009603810051854818848179199515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F04AtanP2 * (q11EdgeS004G036082F04AtanDown ^ 2)) = q11EdgeS004G036082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04AtanDown ^ 2) 2 q11EdgeS004G036082F04AtanP2 q11EdgeS004G036082F04AtanP3 q11EdgeS004G036082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3220901ee6acb2ec : q11EdgeS004G036082F04AtanP4 = N3.frac (19009108877564219604109151079735917261414758706154257659816163102510434383320250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanP4_exact : (q11EdgeS004G036082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G036082F04AtanP4 = N3.frac (19009108877564219604109151079735917261414758706154257659816163102510434383320250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3220901ee6acb2ec
  have hBridge2 : q11EdgeS004G036082F04AtanP3 = N3.frac (9103770871458464251158408894526009603810051854818848179199515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_14509ac1615ac4d2
  have hBridge3 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge10 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9103770871458464251158408894526009603810051854818848179199515625 : Int) * (2088047815126840567225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (19009108877564219604109151079735917261414758706154257659816163102510434383320250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F04AtanP3 * (q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (19009108877564219604109151079735917261414758706154257659816163102510434383320250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19009108877564219604109151079735917261414758706154257659816163102510434383320250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (19009108877564219604109151079735917261414758706154257659816163102510434383320250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F04AtanP3 * (q11EdgeS004G036082F04AtanDown ^ 2)) = q11EdgeS004G036082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04AtanDown ^ 2) 3 q11EdgeS004G036082F04AtanP3 q11EdgeS004G036082F04AtanP4 q11EdgeS004G036082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dbf03ae72bac2c04 : q11EdgeS004G036082F04AtanP5 = N3.frac (39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanP5_exact : (q11EdgeS004G036082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G036082F04AtanP5 = N3.frac (39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dbf03ae72bac2c04
  have hBridge2 : q11EdgeS004G036082F04AtanP4 = N3.frac (19009108877564219604109151079735917261414758706154257659816163102510434383320250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3220901ee6acb2ec
  have hBridge3 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge10 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19009108877564219604109151079735917261414758706154257659816163102510434383320250390625 : Int) * (2088047815126840567225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F04AtanP4 * (q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F04AtanP4 * (q11EdgeS004G036082F04AtanDown ^ 2)) = q11EdgeS004G036082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04AtanDown ^ 2) 4 q11EdgeS004G036082F04AtanP4 q11EdgeS004G036082F04AtanP5 q11EdgeS004G036082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ae52a99181956f07 : q11EdgeS004G036082F04AtanP6 = N3.frac (82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanP6_exact : (q11EdgeS004G036082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G036082F04AtanP6 = N3.frac (82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ae52a99181956f07
  have hBridge2 : q11EdgeS004G036082F04AtanP5 = N3.frac (39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dbf03ae72bac2c04
  have hBridge3 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45695161835 : Int) * (-45695161835 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2088047815126840567225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F04AtanDown ^ 2) = (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanDown) := pow_two q11EdgeS004G036082F04AtanDown
  have hBridge10 : (q11EdgeS004G036082F04AtanDown ^ 2) = N3.frac (2088047815126840567225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39691928259306197419012306624497142478484795673781141359801265807800416745938260592058911372750902822265625 : Int) * (2088047815126840567225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F04AtanP5 * (q11EdgeS004G036082F04AtanDown ^ 2)) = N3.frac (82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F04AtanP5 * (q11EdgeS004G036082F04AtanDown ^ 2)) = q11EdgeS004G036082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F04AtanDown ^ 2) 5 q11EdgeS004G036082F04AtanP5 q11EdgeS004G036082F04AtanP6 q11EdgeS004G036082F04AtanP5_exact hBridge19
def q11EdgeS004G036082F04AtanSeries : QI := ⟨((-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215 : Rat) / (9009 * 2 ^ 507)), ((-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G036082F04AtanShifted : QI := ⟨((291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G036082F04AtanPositive : QI := ⟨((2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G036082F04AtanValue : QI := ⟨((1548932664403 : Rat) / 1099511627776), ((1548932664405 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a13fb2d95b7833fd : q11EdgeS004G036082F04AtanSeries.lo = N3.frac (-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93198805f0146893 : q11EdgeS004G036082F04AtanSeries.hi = N3.frac (-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanSeries_exact : atser q11EdgeS004G036082F04AtanRatio = q11EdgeS004G036082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082F04AtanRatio q11EdgeS004G036082F04AtanDown q11EdgeS004G036082F04AtanUp q11EdgeS004G036082F04AtanH0 q11EdgeS004G036082F04AtanP6 q11EdgeS004G036082F04AtanSeries
    q11EdgeS004G036082F04AtanDown_exact q11EdgeS004G036082F04AtanUp_exact q11EdgeS004G036082F04AtanH0_exact q11EdgeS004G036082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F04AtanDown = N3.frac (-45695161835) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G036082F04AtanUp = N3.frac (-91390323669) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082F04AtanH0 = N3.frac (1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a76106ed58e193f
  have hBridge7 : q11EdgeS004G036082F04AtanP6 = N3.frac (82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ae52a99181956f07
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-45695161835 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45695161834 rfl
  have hBridge11 : q11EdgeS004G036082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-45695161835 : Int) * (1743549887528848695010252944840848616179530629232254583339993266505092631888830831290906182946339496219573304055487831257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-79671794278026789349722065298787905835059451517107254987641487140760492665826206564775539993535100400605772823461178269161786476595 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanH0) = N3.frac (-79671794278026789349722065298787905835059451517107254987641487140760492665826206564775539993535100400605772823461178269161786476595) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G036082F04AtanDown) = N3.frac (45695161835) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45695161835) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45695161835 : Int) * (82878644080015605631391691270976635797450704749722818846339787934796970510780197843795413931477789826444799553466400234619140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3787153053901677788651980688901634211268364233973387378575884607080127995357823752585549490229691206827511678289782893955803600447998046875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G036082F04AtanDown) * q11EdgeS004G036082F04AtanP6) = N3.frac (3787153053901677788651980688901634211268364233973387378575884607080127995357823752585549490229691206827511678289782893955803600447998046875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3787153053901677788651980688901634211268364233973387378575884607080127995357823752585549490229691206827511678289782893955803600447998046875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3787153053901677788651980688901634211268364233973387378575884607080127995357823752585549490229691206827511678289782893955803600447998046875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G036082F04AtanDown) * q11EdgeS004G036082F04AtanP6) / (13 : Rat)) = N3.frac (3787153053901677788651980688901634211268364233973387378575884607080127995357823752585549490229691206827511678289782893955803600447998046875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-79671794278026789349722065298787905835059451517107254987641487140760492665826206564775539993535100400605772823461178269161786476595 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3787153053901677788651980688901634211268364233973387378575884607080127995357823752585549490229691206827511678289782893955803600447998046875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanH0) - (((-q11EdgeS004G036082F04AtanDown) * q11EdgeS004G036082F04AtanP6) / (13 : Rat))) = N3.frac (-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-79671794278026789349722065298787905835059451517107254987641487140760492665826206564775539993535100400605772823461178269161786476595 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3787153053901677788651980688901634211268364233973387378575884607080127995357823752585549490229691206827511678289782893955803600447998046875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-313031189892625267847739110954753000066442561353618015583561667802887800398051337767965045672199933462945818792413221943593810112118959863198173492987855465 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanH0) + (((-q11EdgeS004G036082F04AtanDown) * q11EdgeS004G036082F04AtanP6) / (13 : Rat))) = N3.frac (-313031189892625267847739110954753000066442561353618015583561667802887800398051337767965045672199933462945818792413221943593810112118959863198173492987855465) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-91390323669 : Int) * 549755813888 - (-45695161835 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G036082F04AtanUp - q11EdgeS004G036082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-313031189892625267847739110954753000066442561353618015583561667802887800398051337767965045672199933462945818792413221943593810112118959863198173492987855465 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanH0) + (((-q11EdgeS004G036082F04AtanDown) * q11EdgeS004G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F04AtanUp - q11EdgeS004G036082F04AtanDown)) = N3.frac (-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G036082F04AtanSeries.lo = N3.frac (-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a13fb2d95b7833fd
  have hBridge53 : q11EdgeS004G036082F04AtanSeries.hi = N3.frac (-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93198805f0146893
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanH0) - (((-q11EdgeS004G036082F04AtanDown) * q11EdgeS004G036082F04AtanP6) / (13 : Rat))) = q11EdgeS004G036082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G036082F04AtanDown * q11EdgeS004G036082F04AtanH0) + (((-q11EdgeS004G036082F04AtanDown) * q11EdgeS004G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F04AtanUp - q11EdgeS004G036082F04AtanDown)) = q11EdgeS004G036082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3552b12e01f4ba70 : q11EdgeS004G036082F04AtanShifted.lo = N3.frac (291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2d6a7bb5fdf2c65 : q11EdgeS004G036082F04AtanShifted.hi = N3.frac (291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanShifted_exact : atanS q11EdgeS004G036082F04AtanReduced = q11EdgeS004G036082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082F04AtanReduced q11EdgeS004G036082F04AtanRatio q11EdgeS004G036082F04AtanIndex q11EdgeS004G036082F04AtanSeries q11EdgeS004G036082F04AtanShifted
    q11EdgeS004G036082F04AtanIndex_exact q11EdgeS004G036082F04AtanRatio_exact q11EdgeS004G036082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082F04AtanSeries.lo = N3.frac (-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a13fb2d95b7833fd
  have hBridge9 : q11EdgeS004G036082F04AtanSeries.hi = N3.frac (-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93198805f0146893
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-313031189892630516841871818680168071711677379018634833536389954917794506574116750825366611615921017034539277144425884874779919751209982606988394418280824215 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G036082F04AtanSeries.lo) = N3.frac (291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-313031189889192182802597903189553194226207376386761433470857966008687343238717234497087693563842531402093890183016385905694304220314139207327237438016619113 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G036082F04AtanSeries.hi) = N3.frac (291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082F04AtanShifted.lo = N3.frac (291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3552b12e01f4ba70
  have hBridge21 : q11EdgeS004G036082F04AtanShifted.hi = N3.frac (291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2d6a7bb5fdf2c65
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G036082F04AtanSeries.lo) = q11EdgeS004G036082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G036082F04AtanSeries.hi) = q11EdgeS004G036082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eef4a0cdb0b1a7e1 : q11EdgeS004G036082F04AtanPositive.lo = N3.frac (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f3405ec2517f7e5 : q11EdgeS004G036082F04AtanPositive.hi = N3.frac (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F04AtanPositive_exact : atanP q11EdgeS004G036082F04AtanMagnitude = q11EdgeS004G036082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082F04AtanMagnitude q11EdgeS004G036082F04AtanReduced q11EdgeS004G036082F04AtanShifted q11EdgeS004G036082F04AtanPositive
    q11EdgeS004G036082F04AtanReduced_exact q11EdgeS004G036082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F04AtanMagnitude = N3.frac (40593301453990609) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (1 : Int) * 6636348437500000 < (40593301453990609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33956953016490608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082F04AtanShifted.lo = N3.frac (291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3552b12e01f4ba70
  have hBridge24 : q11EdgeS004G036082F04AtanShifted.hi = N3.frac (291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2d6a7bb5fdf2c65
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (291678388782695680070137605732912144001852599169807067344068256067551068970702437102288734675397419234689128656004588942404103481270094235174937727672333186628962154599299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F04AtanShifted.hi) = N3.frac (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (291678388781056154634297309300813668991529598222605491444617076884323306828690799822928676934584272559068624129665486659718187489465031129749103655604592380268496248220797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F04AtanShifted.lo) = N3.frac (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082F04AtanPositive.lo = N3.frac (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eef4a0cdb0b1a7e1
  have hBridge46 : q11EdgeS004G036082F04AtanPositive.hi = N3.frac (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f3405ec2517f7e5
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F04AtanShifted.hi) = q11EdgeS004G036082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F04AtanShifted.lo) = q11EdgeS004G036082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082F04AtanValue_exact : atanI q11EdgeS004G036082F04AtanArgument = q11EdgeS004G036082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082F04AtanArgument q11EdgeS004G036082F04AtanMagnitude q11EdgeS004G036082F04AtanPositive q11EdgeS004G036082F04AtanValue
    q11EdgeS004G036082F04AtanMagnitude_exact q11EdgeS004G036082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F04AtanArgument = N3.frac (40593301453990609) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (0 : Int) * 6636348437500000 ≤ (40593301453990609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40593301453990609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F04AtanPositive.lo = N3.frac (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eef4a0cdb0b1a7e1
  have hBridge10 : q11EdgeS004G036082F04AtanPositive.hi = N3.frac (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f3405ec2517f7e5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1548932664403 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 427258073475850867461925369526164601867240080638824096246714311336436205482808551245711893352197639079989298510182637109210063830084952078134258028688551962030907857043456 rfl
  have hInt13 : (2535637648627032949076953291223313253572541054874617561304342672481352392233484776350910233549686485976086851080061462621344580046529233817450034437685936362136286836141181 : Int) * 1099511627776 < ((1548932664403 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1372667218671142669339150434839060054036063642066374310031054971816522130198936630940773718327738307683459074128073507893355748195176370310625306488687448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G036082F04AtanPositive.lo) = N3.frac (1548932664403) 1099511627776 := root129_rdn_cert (1548932664403 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1548932664405 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 430010071964971450310474946851952208782614346232457837800914088017997058573533869534755632615948047349070196592949280697954831339013066293370440708763942237953751030693887 rfl
  have hInt17 : (2535637648628672474521793214116146696266869434843645260483310370278106146406885260046035082968908358562639783664800244637847737901525577647888697569879983780440550565106563 : Int) * 1099511627776 ≤ (1548932664405 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1369915220182022086490600857513272447120689376472740568476855195134961277108211312651729979063987899414378176045306864304610980686248256095389123808612057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G036082F04AtanPositive.hi) = N3.frac (1548932664405) 1099511627776 := root129_rup_cert (1548932664405 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082F04AtanValue.lo = N3.frac (1548932664403) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G036082F04AtanValue.hi = N3.frac (1548932664405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1548932664403 : Int) * 1099511627776 = (1548932664403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082F04AtanPositive.lo) = q11EdgeS004G036082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1548932664405 : Int) * 1099511627776 = (1548932664405 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082F04AtanPositive.hi) = q11EdgeS004G036082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082F04 : EV := ⟨⟨((457441889641 : Rat) / 68719476736), ((7319070234269 : Rat) / 1099511627776)⟩, ⟨((1011795003761 : Rat) / 549755813888), ((4047180015047 : Rat) / 2199023255552)⟩, ⟨((1548932664403 : Rat) / 1099511627776), ((1548932664405 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G036082F04AtU_exact : edge q11EdgeS004G036082F04U q11EdgeS004G036082Y = q11EdgeS004G036082F04 := by
  refine q11Edge082_exact q11EdgeS004G036082F04U q11EdgeS004G036082Y q11EdgeS004G036082F04LogArgument q11EdgeS004G036082F04AtanArgument q11EdgeS004G036082F04LogValue q11EdgeS004G036082F04AtanValue q11EdgeS004G036082F04
    q11EdgeS004G036082F04LogArgument_exact q11EdgeS004G036082F04AtanArgument_exact q11EdgeS004G036082F04LogValue_exact q11EdgeS004G036082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F04U = N3.frac (40593301453990609) (6529606572111250) := rfl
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
  have hInt18 : (0 : Int) * 6529606572111250 ≤ (40593301453990609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40593301453990609 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082F04LogValue.lo = N3.frac (1011795003761) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G036082F04LogValue.hi = N3.frac (4047180015047) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1011795003761 : Int) * (549755813888 : Int) = (1011795003761 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.lo) = N3.frac (1011795003761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4047180015047 : Int) * (2199023255552 : Int) = (4047180015047 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.hi) = N3.frac (4047180015047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082F04AtanValue.lo = N3.frac (1548932664403) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G036082F04AtanValue.hi = N3.frac (1548932664405) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1011795003761 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (462039189873 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.lo) - (1 : Rat)) = N3.frac (462039189873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40593301453990609 : Int) * (462039189873 : Int) * (3589689175419454006231040000 : Int) = (18755696118072293965309902657 : Int) * 6529606572111250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.lo) - (1 : Rat))) = N3.frac (18755696118072293965309902657) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (1548932664403 : Int) * (358968917541945400623104 : Int) = (513962843360178046015625 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082F04AtanValue.lo) = N3.frac (513962843360178046015625) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((18755696118072293965309902657 : Int) * 358968917541945400623104 + (513962843360178046015625 : Int) * 3589689175419454006231040000) * (3589689175419454006231040000 : Int) = (23895324551674074425466152657 : Int) * 3589689175419454006231040000 * 358968917541945400623104 := rfl
  have hBridge57 : ((q11EdgeS004G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F04AtanValue.lo)) = N3.frac (23895324551674074425466152657) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4047180015047 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1848156759495 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.hi) - (1 : Rat)) = N3.frac (1848156759495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2871751340335563204984832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (40593301453990609 : Int) * (1848156759495 : Int) * (2871751340335563204984832000 : Int) = (15004556894482191153120316491 : Int) * 6529606572111250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.hi) - (1 : Rat))) = N3.frac (15004556894482191153120316491) (2871751340335563204984832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (1548932664405 : Int) * (358968917541945400623104 : Int) = (513962843360841680859375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082F04AtanValue.hi) = N3.frac (513962843360841680859375) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2871751340335563204984832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2871751340335563204984832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15004556894482191153120316491 : Int) * 358968917541945400623104 + (513962843360841680859375 : Int) * 2871751340335563204984832000) * (2871751340335563204984832000 : Int) = (19116259641368924599995316491 : Int) * 2871751340335563204984832000 * 358968917541945400623104 := rfl
  have hBridge77 : ((q11EdgeS004G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F04AtanValue.hi)) = N3.frac (19116259641368924599995316491) (2871751340335563204984832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3589689175419454006231040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7319070234256 : Int) * 3589689175419454006231040000 ≤ (23895324551674074425466152657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3488286917425879031671160832 rfl
  have hInt80 : (23895324551674074425466152657 : Int) * 1099511627776 < ((7319070234256 : Int)+1) * 3589689175419454006231040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101402257993574974559879167 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F04AtanValue.lo))) = N3.frac (7319070234256) 1099511627776 := root129_rdn_cert (7319070234256 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2871751340335563204984832000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7319070234269 : Int)-1) * 2871751340335563204984832000 < (19116259641368924599995316491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946691443404865369083478015 rfl
  have hInt84 : (19116259641368924599995316491 : Int) * 1099511627776 ≤ (7319070234269 : Int) * 2871751340335563204984832000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1925059896930697835901353984 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F04AtanValue.hi))) = N3.frac (7319070234269) 1099511627776 := root129_rup_cert (7319070234269 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082F04.g.lo = N3.frac (457441889641) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7319070234256 : Int) * 68719476736 = (457441889641 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F04AtanValue.lo))) = q11EdgeS004G036082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082F04.g.hi = N3.frac (7319070234269) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7319070234269 : Int) * 1099511627776 = (7319070234269 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F04AtanValue.hi))) = q11EdgeS004G036082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082F04.l.lo = N3.frac (1011795003761) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1011795003761 : Int) * 549755813888 = (1011795003761 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.lo) = q11EdgeS004G036082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082F04.l.hi = N3.frac (4047180015047) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4047180015047 : Int) * 2199023255552 = (4047180015047 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F04LogValue.hi) = q11EdgeS004G036082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082F04.a.lo = N3.frac (1548932664403) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1548932664403 : Int) * 1099511627776 = (1548932664403 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G036082F04AtanValue.lo = q11EdgeS004G036082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082F04.a.hi = N3.frac (1548932664405) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1548932664405 : Int) * 1099511627776 = (1548932664405 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G036082F04AtanValue.hi = q11EdgeS004G036082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082F04_exact : edge (q11EdgeS004G036082X + frequencyEdge 4) q11EdgeS004G036082Y = q11EdgeS004G036082F04 := by
  rw [q11EdgeS004G036082F04U_exact]
  exact q11EdgeS004G036082F04AtU_exact

end Li2Lean.P0.Q11Data
end
