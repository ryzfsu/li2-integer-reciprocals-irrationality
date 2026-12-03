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
def q11EdgeS004G036082F01U : Rat := ((21004481737656859 : Rat) / 6529606572111250)
def q11EdgeS004G036082F01LogArgument : Rat := ((485229373651469194314249629745881 : Rat) / 42635761986558428646282376562500)
def q11EdgeS004G036082F01AtanArgument : Rat := ((21004481737656859 : Rat) / 6636348437500000)
theorem q11EdgeS004G036082F01U_exact : q11EdgeS004G036082X + frequencyEdge 1 = q11EdgeS004G036082F01U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 2 + (3 : Int) * 3264803286055625) * (6529606572111250 : Int) = (21004481737656859 : Int) * 3264803286055625 * 2 := rfl
  have hBridge7 : (q11EdgeS004G036082X + frequencyEdge 1) = N3.frac (21004481737656859) (6529606572111250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082F01U = N3.frac (21004481737656859) (6529606572111250) := rfl
  have hInt9 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21004481737656859 : Int) * 6529606572111250 = (21004481737656859 : Int) * 6529606572111250 := rfl
  have hBridge12 : (q11EdgeS004G036082X + frequencyEdge 1) = q11EdgeS004G036082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082F01LogArgument_exact : q11EdgeS004G036082F01U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082F01LogArgument := by
  have hBridge1 : q11EdgeS004G036082F01U = N3.frac (21004481737656859) (6529606572111250) := rfl
  have hInt2 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21004481737656859 : Int) * (21004481737656859 : Int) * (42635761986558428646282376562500 : Int) = (441188253067560502907999629745881 : Int) * 6529606572111250 * 6529606572111250 := rfl
  have hBridge6 : (q11EdgeS004G036082F01U * q11EdgeS004G036082F01U) = N3.frac (441188253067560502907999629745881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01U ^ 2) = (q11EdgeS004G036082F01U * q11EdgeS004G036082F01U) := pow_two q11EdgeS004G036082F01U
  have hBridge8 : (q11EdgeS004G036082F01U ^ 2) = N3.frac (441188253067560502907999629745881) (42635761986558428646282376562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((441188253067560502907999629745881 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 42635761986558428646282376562500) * (42635761986558428646282376562500 : Int) = (485229373651469194314249629745881 : Int) * 42635761986558428646282376562500 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082F01U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (485229373651469194314249629745881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082F01LogArgument = N3.frac (485229373651469194314249629745881) (42635761986558428646282376562500) := rfl
  have hInt23 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485229373651469194314249629745881 : Int) * 42635761986558428646282376562500 = (485229373651469194314249629745881 : Int) * 42635761986558428646282376562500 := rfl
  have hBridge26 : ((q11EdgeS004G036082F01U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082F01AtanArgument_exact : q11EdgeS004G036082F01U / q11EdgeS004G036082Y = q11EdgeS004G036082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G036082F01U = N3.frac (21004481737656859) (6529606572111250) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21004481737656859 : Int) * 5223685257689 * (6636348437500000 : Int) = (21004481737656859 : Int) * 6529606572111250 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082F01U / q11EdgeS004G036082Y) = N3.frac (21004481737656859) (6636348437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082F01AtanArgument = N3.frac (21004481737656859) (6636348437500000) := rfl
  have hInt10 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21004481737656859 : Int) * 6636348437500000 = (21004481737656859 : Int) * 6636348437500000 := rfl
  have hBridge13 : (q11EdgeS004G036082F01U / q11EdgeS004G036082Y) = q11EdgeS004G036082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082F01LogK : Int := 4
def q11EdgeS004G036082F01LogDown : Rat := ((782083094111 : Rat) / 1099511627776)
def q11EdgeS004G036082F01LogUp : Rat := ((24440096691 : Rat) / 34359738368)
def q11EdgeS004G036082F01LogY : Rat := ((-317428533665 : Rat) / 1881594721887)
theorem q11EdgeS004G036082F01LogK_exact : logRed q11EdgeS004G036082F01LogArgument = q11EdgeS004G036082F01LogK := by
  have hBridge1 : q11EdgeS004G036082F01LogArgument = N3.frac (485229373651469194314249629745881) (42635761986558428646282376562500) := rfl
  have hInt2 : (42635761986558428646282376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9858915867087867576328151504021 : Int) * 485229373651469194314249629745881 + (-112202417599051099378256939716515 : Int) * 42635761986558428646282376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082F01LogArgument.num = (485229373651469194314249629745881 : Int) ∧ q11EdgeS004G036082F01LogArgument.den = (42635761986558428646282376562500 : Nat) := N3.canonical hInt2 (9858915867087867576328151504021) (-112202417599051099378256939716515) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 485229373651469194314249629745881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (485229373651469194314249629745881 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 485229373651469194314249629745881 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 105 ≤ 42635761986558428646282376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42635761986558428646282376562500 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42635761986558428646282376562500 = 105 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (341086095892467429170259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (485229373651469194314249629745881 : Int) * 1 * (341086095892467429170259012500000 : Int) = (485229373651469194314249629745881 : Int) * 42635761986558428646282376562500 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082F01LogArgument / pow2z (3 : Int)) = N3.frac (485229373651469194314249629745881) (341086095892467429170259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (341086095892467429170259012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341086095892467429170259012499999 rfl
  have hInt41 : (4 : Int) * 341086095892467429170259012500000 < (485229373651469194314249629745881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91343737384537866261712839237642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G036082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (108 : Int) - 105 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G036082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 485229373651469194314249629745881 : Int) - (Nat.log2 42635761986558428646282376562500 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G036082F01LogArgument (3) he hBridge42
theorem q11EdgeS004G036082F01LogDown_exact : rdn (q11EdgeS004G036082F01LogArgument / pow2z q11EdgeS004G036082F01LogK) = q11EdgeS004G036082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogArgument = N3.frac (485229373651469194314249629745881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485229373651469194314249629745881 : Int) * 1 * (682172191784934858340518025000000 : Int) = (485229373651469194314249629745881 : Int) * 42635761986558428646282376562500 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F01LogArgument / pow2z q11EdgeS004G036082F01LogK) = N3.frac (485229373651469194314249629745881) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (682172191784934858340518025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (782083094111 : Int) * 682172191784934858340518025000000 ≤ (485229373651469194314249629745881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 611468846848042643332076766190656 rfl
  have hInt18 : (485229373651469194314249629745881 : Int) * 1099511627776 < ((782083094111 : Int)+1) * 682172191784934858340518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70703344936892215008441258809343 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082F01LogArgument / pow2z q11EdgeS004G036082F01LogK)) = N3.frac (782083094111) 1099511627776 := root129_rdn_cert (782083094111 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F01LogDown = N3.frac (782083094111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782083094111 : Int) * 1099511627776 = (782083094111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082F01LogArgument / pow2z q11EdgeS004G036082F01LogK)) = q11EdgeS004G036082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F01LogUp_exact : rup (q11EdgeS004G036082F01LogArgument / pow2z q11EdgeS004G036082F01LogK) = q11EdgeS004G036082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogArgument = N3.frac (485229373651469194314249629745881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485229373651469194314249629745881 : Int) * 1 * (682172191784934858340518025000000 : Int) = (485229373651469194314249629745881 : Int) * 42635761986558428646282376562500 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F01LogArgument / pow2z q11EdgeS004G036082F01LogK) = N3.frac (485229373651469194314249629745881) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (682172191784934858340518025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((782083094112 : Int)-1) * 682172191784934858340518025000000 < (485229373651469194314249629745881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611468846848042643332076766190655 rfl
  have hInt18 : (485229373651469194314249629745881 : Int) * 1099511627776 ≤ (782083094112 : Int) * 682172191784934858340518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70703344936892215008441258809344 rfl
  have hBridge19 : (rup (q11EdgeS004G036082F01LogArgument / pow2z q11EdgeS004G036082F01LogK)) = N3.frac (782083094112) 1099511627776 := root129_rup_cert (782083094112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F01LogUp = N3.frac (24440096691) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782083094112 : Int) * 34359738368 = (24440096691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082F01LogArgument / pow2z q11EdgeS004G036082F01LogK)) = q11EdgeS004G036082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F01LogY_exact : logCoordinate q11EdgeS004G036082F01LogDown = q11EdgeS004G036082F01LogY := by
  have hBridge1 : q11EdgeS004G036082F01LogDown = N3.frac (782083094111) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((782083094111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-317428533665 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082F01LogDown - (1 : Rat)) = N3.frac (-317428533665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((782083094111 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1881594721887 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082F01LogDown + (1 : Rat)) = N3.frac (1881594721887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-317428533665 : Int) * 1099511627776 * (1881594721887 : Int) = (-317428533665 : Int) * 1099511627776 * (1881594721887 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082F01LogDown - (1 : Rat)) / (q11EdgeS004G036082F01LogDown + (1 : Rat))) = N3.frac (-317428533665) (1881594721887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082F01LogDown = ((q11EdgeS004G036082F01LogDown - (1 : Rat)) / (q11EdgeS004G036082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082F01LogDown = N3.frac (-317428533665) (1881594721887) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt23 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-317428533665 : Int) * 1881594721887 = (-317428533665 : Int) * 1881594721887 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082F01LogDown = q11EdgeS004G036082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082F01LogH0 : Rat := ((1601620400541125615370658190887362134962765929191097385644979120391288405258486014038399426572236562709755266837090475301524 : Rat) / 1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199)
def q11EdgeS004G036082F01LogH1 : Rat := ((151956556579181535974963405466846866275706095503698949451206086167530135632887003661468725035235037 : Rat) / 448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471)
def q11EdgeS004G036082F01LogH2 : Rat := ((129187226600840922904661637744947396101973264584103438342296509075060599584 : Rat) / 632781075400399414720162362251743777417290043765023837355223750200670499795)
def q11EdgeS004G036082F01LogH3 : Rat := ((5222288010642366312251464952118701414277438177173 : Rat) / 35746317264165777734649342858942178427494366643511)
def q11EdgeS004G036082F01LogH4 : Rat := ((491990537501550543089364 : Rat) / 4327153963529242849472051)
def q11EdgeS004G036082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F01LogP1 : Rat := ((100760873984712038332225 : Rat) / 3540398697433016876840769)
def q11EdgeS004G036082F01LogP2 : Rat := ((10152753726163019241586708501255357759473450625 : Rat) / 12534422936785402582279639703784919708342180511361)
def q11EdgeS004G036082F01LogP3 : Rat := ((1023000338799727575473153858073582593291102034877172228477190883890625 : Rat) / 44376854638469569344011386443628784390303457614689983398937769494592476609)
def q11EdgeS004G036082F01LogP4 : Rat := ((103078408224117071500884873049519923970384194065802510598700932366305826912418454244312890625 : Rat) / 157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321)
def q11EdgeS004G036082F01LogP5 : Rat := ((10386270501614965249044086481449155993495053742830508536101643801817565251260768596566299078233833023331693837890625 : Rat) / 556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849)
def q11EdgeS004G036082F01LogP6 : Rat := ((1046529693184357404673478008442727043877463159343394495092605825079088803095710789266819227273245328006528707897468818793315950136962890625 : Rat) / 1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881)
theorem q11EdgeS004G036082F01LogH6_exact : hsum (q11EdgeS004G036082F01LogY ^ 2) 6 0 = q11EdgeS004G036082F01LogH6 := by
  have hBridge1 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt2 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge6 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge8 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082F01LogH5_exact : hsum (q11EdgeS004G036082F01LogY ^ 2) 5 1 = q11EdgeS004G036082F01LogH5 := by
  have hBridge1 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt2 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge6 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge8 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100760873984712038332225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3540398697433016876840769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH6)) = q11EdgeS004G036082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 5 0 q11EdgeS004G036082F01LogH6 q11EdgeS004G036082F01LogH5 q11EdgeS004G036082F01LogH6_exact hBridge32
theorem q11EdgeS004G036082F01LogH4_exact : hsum (q11EdgeS004G036082F01LogY ^ 2) 4 2 = q11EdgeS004G036082F01LogH4 := by
  have hBridge1 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt2 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge6 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge8 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogH4 = N3.frac (491990537501550543089364) (4327153963529242849472051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38944385671763185645248459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100760873984712038332225 : Int) * (1 : Int) * (38944385671763185645248459 : Int) = (100760873984712038332225 : Int) * 3540398697433016876840769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH5) = N3.frac (100760873984712038332225) (38944385671763185645248459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38944385671763185645248459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4327153963529242849472051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38944385671763185645248459 + (100760873984712038332225 : Int) * 9) * (4327153963529242849472051 : Int) = (491990537501550543089364 : Int) * 9 * 38944385671763185645248459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH5)) = N3.frac (491990537501550543089364) (4327153963529242849472051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4327153963529242849472051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4327153963529242849472051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (491990537501550543089364 : Int) * 4327153963529242849472051 = (491990537501550543089364 : Int) * 4327153963529242849472051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH5)) = q11EdgeS004G036082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 4 1 q11EdgeS004G036082F01LogH5 q11EdgeS004G036082F01LogH4 q11EdgeS004G036082F01LogH5_exact hBridge32
theorem q11EdgeS004G036082F01LogH3_exact : hsum (q11EdgeS004G036082F01LogY ^ 2) 3 3 = q11EdgeS004G036082F01LogH3 := by
  have hBridge1 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt2 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge6 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge8 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogH3 = N3.frac (5222288010642366312251464952118701414277438177173) (35746317264165777734649342858942178427494366643511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F01LogH4 = N3.frac (491990537501550543089364) (4327153963529242849472051) := rfl
  have hInt19 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4327153963529242849472051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5106616752023682533521334694134596918213480949073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100760873984712038332225 : Int) * (491990537501550543089364 : Int) * (5106616752023682533521334694134596918213480949073 : Int) = (16524465516954825532875751140586356580565318300 : Int) * 3540398697433016876840769 * 4327153963529242849472051 := rfl
  have hBridge23 : ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH4) = N3.frac (16524465516954825532875751140586356580565318300) (5106616752023682533521334694134596918213480949073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5106616752023682533521334694134596918213480949073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35746317264165777734649342858942178427494366643511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5106616752023682533521334694134596918213480949073 + (16524465516954825532875751140586356580565318300 : Int) * 7) * (35746317264165777734649342858942178427494366643511 : Int) = (5222288010642366312251464952118701414277438177173 : Int) * 7 * 5106616752023682533521334694134596918213480949073 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH4)) = N3.frac (5222288010642366312251464952118701414277438177173) (35746317264165777734649342858942178427494366643511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35746317264165777734649342858942178427494366643511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35746317264165777734649342858942178427494366643511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5222288010642366312251464952118701414277438177173 : Int) * 35746317264165777734649342858942178427494366643511 = (5222288010642366312251464952118701414277438177173 : Int) * 35746317264165777734649342858942178427494366643511 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH4)) = q11EdgeS004G036082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 3 2 q11EdgeS004G036082F01LogH4 q11EdgeS004G036082F01LogH3 q11EdgeS004G036082F01LogH4_exact hBridge32
theorem q11EdgeS004G036082F01LogH2_exact : hsum (q11EdgeS004G036082F01LogY ^ 2) 2 4 = q11EdgeS004G036082F01LogH2 := by
  have hBridge1 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt2 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge6 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge8 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogH2 = N3.frac (129187226600840922904661637744947396101973264584103438342296509075060599584) (632781075400399414720162362251743777417290043765023837355223750200670499795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F01LogH3 = N3.frac (5222288010642366312251464952118701414277438177173) (35746317264165777734649342858942178427494366643511) := rfl
  have hInt19 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35746317264165777734649342858942178427494366643511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126556215080079882944032472450348755483458008753004767471044750040134099959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100760873984712038332225 : Int) * (5222288010642366312251464952118701414277438177173 : Int) * (126556215080079882944032472450348755483458008753004767471044750040134099959 : Int) = (526202304152207992125833058919728123703051166219734174250351806985299925 : Int) * 3540398697433016876840769 * 35746317264165777734649342858942178427494366643511 := rfl
  have hBridge23 : ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH3) = N3.frac (526202304152207992125833058919728123703051166219734174250351806985299925) (126556215080079882944032472450348755483458008753004767471044750040134099959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126556215080079882944032472450348755483458008753004767471044750040134099959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (632781075400399414720162362251743777417290043765023837355223750200670499795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126556215080079882944032472450348755483458008753004767471044750040134099959 + (526202304152207992125833058919728123703051166219734174250351806985299925 : Int) * 5) * (632781075400399414720162362251743777417290043765023837355223750200670499795 : Int) = (129187226600840922904661637744947396101973264584103438342296509075060599584 : Int) * 5 * 126556215080079882944032472450348755483458008753004767471044750040134099959 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH3)) = N3.frac (129187226600840922904661637744947396101973264584103438342296509075060599584) (632781075400399414720162362251743777417290043765023837355223750200670499795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (632781075400399414720162362251743777417290043765023837355223750200670499795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (632781075400399414720162362251743777417290043765023837355223750200670499795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129187226600840922904661637744947396101973264584103438342296509075060599584 : Int) * 632781075400399414720162362251743777417290043765023837355223750200670499795 = (129187226600840922904661637744947396101973264584103438342296509075060599584 : Int) * 632781075400399414720162362251743777417290043765023837355223750200670499795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH3)) = q11EdgeS004G036082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 2 3 q11EdgeS004G036082F01LogH3 q11EdgeS004G036082F01LogH2 q11EdgeS004G036082F01LogH3_exact hBridge32
theorem q11EdgeS004G036082F01LogH1_exact : hsum (q11EdgeS004G036082F01LogY ^ 2) 1 5 = q11EdgeS004G036082F01LogH1 := by
  have hBridge1 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt2 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge6 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge8 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogH1 = N3.frac (151956556579181535974963405466846866275706095503698949451206086167530135632887003661468725035235037) (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F01LogH2 = N3.frac (129187226600840922904661637744947396101973264584103438342296509075060599584) (632781075400399414720162362251743777417290043765023837355223750200670499795) := rfl
  have hInt19 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (632781075400399414720162362251743777417290043765023837355223750200670499795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100760873984712038332225 : Int) * (129187226600840922904661637744947396101973264584103438342296509075060599584 : Int) * (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 : Int) = (2603403571992354231720101290701053517311542076067348445955051215711886079369030509864919977758880 : Int) * 3540398697433016876840769 * 632781075400399414720162362251743777417290043765023837355223750200670499795 := rfl
  have hBridge23 : ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH2) = N3.frac (2603403571992354231720101290701053517311542076067348445955051215711886079369030509864919977758880) (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 + (2603403571992354231720101290701053517311542076067348445955051215711886079369030509864919977758880 : Int) * 3) * (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 : Int) = (151956556579181535974963405466846866275706095503698949451206086167530135632887003661468725035235037 : Int) * 3 * 448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH2)) = N3.frac (151956556579181535974963405466846866275706095503698949451206086167530135632887003661468725035235037) (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151956556579181535974963405466846866275706095503698949451206086167530135632887003661468725035235037 : Int) * 448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 = (151956556579181535974963405466846866275706095503698949451206086167530135632887003661468725035235037 : Int) * 448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH2)) = q11EdgeS004G036082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 1 4 q11EdgeS004G036082F01LogH2 q11EdgeS004G036082F01LogH1 q11EdgeS004G036082F01LogH2_exact hBridge32
theorem q11EdgeS004G036082F01LogH0_exact : hsum (q11EdgeS004G036082F01LogY ^ 2) 0 6 = q11EdgeS004G036082F01LogH0 := by
  have hBridge1 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt2 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge6 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge8 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F01LogH0 = N3.frac (1601620400541125615370658190887362134962765929191097385644979120391288405258486014038399426572236562709755266837090475301524) (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F01LogH1 = N3.frac (151956556579181535974963405466846866275706095503698949451206086167530135632887003661468725035235037) (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471) := rfl
  have hInt19 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100760873984712038332225 : Int) * (151956556579181535974963405466846866275706095503698949451206086167530135632887003661468725035235037 : Int) * (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 : Int) = (15311275448625675757350144549287580565215741379861300216802882776426070869637253261768065706581453182446663268106366167325 : Int) * 3540398697433016876840769 * 448059459021567545229729912528437438275183660282894803015753104855454748660553919454811415172428471 := rfl
  have hBridge23 : ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH1) = N3.frac (15311275448625675757350144549287580565215741379861300216802882776426070869637253261768065706581453182446663268106366167325) (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 + (15311275448625675757350144549287580565215741379861300216802882776426070869637253261768065706581453182446663268106366167325 : Int) * 1) * (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 : Int) = (1601620400541125615370658190887362134962765929191097385644979120391288405258486014038399426572236562709755266837090475301524 : Int) * 1 * 1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH1)) = N3.frac (1601620400541125615370658190887362134962765929191097385644979120391288405258486014038399426572236562709755266837090475301524) (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1601620400541125615370658190887362134962765929191097385644979120391288405258486014038399426572236562709755266837090475301524 : Int) * 1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 = (1601620400541125615370658190887362134962765929191097385644979120391288405258486014038399426572236562709755266837090475301524 : Int) * 1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F01LogY ^ 2) * q11EdgeS004G036082F01LogH1)) = q11EdgeS004G036082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 0 5 q11EdgeS004G036082F01LogH1 q11EdgeS004G036082F01LogH0 q11EdgeS004G036082F01LogH1_exact hBridge32
theorem q11EdgeS004G036082F01LogP0_exact : (q11EdgeS004G036082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F01LogP0 := by
  have hBridge1 : q11EdgeS004G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082F01LogP1_exact : (q11EdgeS004G036082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F01LogP1 := by
  have hBridge1 : q11EdgeS004G036082F01LogP1 = N3.frac (100760873984712038332225) (3540398697433016876840769) := rfl
  have hBridge2 : q11EdgeS004G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt4 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge8 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge10 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (100760873984712038332225 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1 * 3540398697433016876840769 := rfl
  have hBridge15 : (q11EdgeS004G036082F01LogP0 * (q11EdgeS004G036082F01LogY ^ 2)) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100760873984712038332225 : Int) * 3540398697433016876840769 = (100760873984712038332225 : Int) * 3540398697433016876840769 := rfl
  have hBridge19 : (q11EdgeS004G036082F01LogP0 * (q11EdgeS004G036082F01LogY ^ 2)) = q11EdgeS004G036082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 0 q11EdgeS004G036082F01LogP0 q11EdgeS004G036082F01LogP1 q11EdgeS004G036082F01LogP0_exact hBridge19
theorem q11EdgeS004G036082F01LogP2_exact : (q11EdgeS004G036082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F01LogP2 := by
  have hBridge1 : q11EdgeS004G036082F01LogP2 = N3.frac (10152753726163019241586708501255357759473450625) (12534422936785402582279639703784919708342180511361) := rfl
  have hBridge2 : q11EdgeS004G036082F01LogP1 = N3.frac (100760873984712038332225) (3540398697433016876840769) := rfl
  have hBridge3 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt4 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge8 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge10 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge9.trans hBridge8
  have hInt11 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12534422936785402582279639703784919708342180511361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100760873984712038332225 : Int) * (100760873984712038332225 : Int) * (12534422936785402582279639703784919708342180511361 : Int) = (10152753726163019241586708501255357759473450625 : Int) * 3540398697433016876840769 * 3540398697433016876840769 := rfl
  have hBridge15 : (q11EdgeS004G036082F01LogP1 * (q11EdgeS004G036082F01LogY ^ 2)) = N3.frac (10152753726163019241586708501255357759473450625) (12534422936785402582279639703784919708342180511361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12534422936785402582279639703784919708342180511361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12534422936785402582279639703784919708342180511361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10152753726163019241586708501255357759473450625 : Int) * 12534422936785402582279639703784919708342180511361 = (10152753726163019241586708501255357759473450625 : Int) * 12534422936785402582279639703784919708342180511361 := rfl
  have hBridge19 : (q11EdgeS004G036082F01LogP1 * (q11EdgeS004G036082F01LogY ^ 2)) = q11EdgeS004G036082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 1 q11EdgeS004G036082F01LogP1 q11EdgeS004G036082F01LogP2 q11EdgeS004G036082F01LogP1_exact hBridge19
theorem q11EdgeS004G036082F01LogP3_exact : (q11EdgeS004G036082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F01LogP3 := by
  have hBridge1 : q11EdgeS004G036082F01LogP3 = N3.frac (1023000338799727575473153858073582593291102034877172228477190883890625) (44376854638469569344011386443628784390303457614689983398937769494592476609) := rfl
  have hBridge2 : q11EdgeS004G036082F01LogP2 = N3.frac (10152753726163019241586708501255357759473450625) (12534422936785402582279639703784919708342180511361) := rfl
  have hBridge3 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt4 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge8 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge10 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge9.trans hBridge8
  have hInt11 : (12534422936785402582279639703784919708342180511361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44376854638469569344011386443628784390303457614689983398937769494592476609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10152753726163019241586708501255357759473450625 : Int) * (100760873984712038332225 : Int) * (44376854638469569344011386443628784390303457614689983398937769494592476609 : Int) = (1023000338799727575473153858073582593291102034877172228477190883890625 : Int) * 12534422936785402582279639703784919708342180511361 * 3540398697433016876840769 := rfl
  have hBridge15 : (q11EdgeS004G036082F01LogP2 * (q11EdgeS004G036082F01LogY ^ 2)) = N3.frac (1023000338799727575473153858073582593291102034877172228477190883890625) (44376854638469569344011386443628784390303457614689983398937769494592476609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44376854638469569344011386443628784390303457614689983398937769494592476609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44376854638469569344011386443628784390303457614689983398937769494592476609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1023000338799727575473153858073582593291102034877172228477190883890625 : Int) * 44376854638469569344011386443628784390303457614689983398937769494592476609 = (1023000338799727575473153858073582593291102034877172228477190883890625 : Int) * 44376854638469569344011386443628784390303457614689983398937769494592476609 := rfl
  have hBridge19 : (q11EdgeS004G036082F01LogP2 * (q11EdgeS004G036082F01LogY ^ 2)) = q11EdgeS004G036082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 2 q11EdgeS004G036082F01LogP2 q11EdgeS004G036082F01LogP3 q11EdgeS004G036082F01LogP2_exact hBridge19
theorem q11EdgeS004G036082F01LogP4_exact : (q11EdgeS004G036082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F01LogP4 := by
  have hBridge1 : q11EdgeS004G036082F01LogP4 = N3.frac (103078408224117071500884873049519923970384194065802510598700932366305826912418454244312890625) (157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321) := rfl
  have hBridge2 : q11EdgeS004G036082F01LogP3 = N3.frac (1023000338799727575473153858073582593291102034877172228477190883890625) (44376854638469569344011386443628784390303457614689983398937769494592476609) := rfl
  have hBridge3 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt4 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge8 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge10 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge9.trans hBridge8
  have hInt11 : (44376854638469569344011386443628784390303457614689983398937769494592476609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1023000338799727575473153858073582593291102034877172228477190883890625 : Int) * (100760873984712038332225 : Int) * (157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321 : Int) = (103078408224117071500884873049519923970384194065802510598700932366305826912418454244312890625 : Int) * 44376854638469569344011386443628784390303457614689983398937769494592476609 * 3540398697433016876840769 := rfl
  have hBridge15 : (q11EdgeS004G036082F01LogP3 * (q11EdgeS004G036082F01LogY ^ 2)) = N3.frac (103078408224117071500884873049519923970384194065802510598700932366305826912418454244312890625) (157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103078408224117071500884873049519923970384194065802510598700932366305826912418454244312890625 : Int) * 157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321 = (103078408224117071500884873049519923970384194065802510598700932366305826912418454244312890625 : Int) * 157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321 := rfl
  have hBridge19 : (q11EdgeS004G036082F01LogP3 * (q11EdgeS004G036082F01LogY ^ 2)) = q11EdgeS004G036082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 3 q11EdgeS004G036082F01LogP3 q11EdgeS004G036082F01LogP4 q11EdgeS004G036082F01LogP3_exact hBridge19
theorem q11EdgeS004G036082F01LogP5_exact : (q11EdgeS004G036082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F01LogP5 := by
  have hBridge1 : q11EdgeS004G036082F01LogP5 = N3.frac (10386270501614965249044086481449155993495053742830508536101643801817565251260768596566299078233833023331693837890625) (556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849) := rfl
  have hBridge2 : q11EdgeS004G036082F01LogP4 = N3.frac (103078408224117071500884873049519923970384194065802510598700932366305826912418454244312890625) (157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321) := rfl
  have hBridge3 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt4 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge8 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge10 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge9.trans hBridge8
  have hInt11 : (157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103078408224117071500884873049519923970384194065802510598700932366305826912418454244312890625 : Int) * (100760873984712038332225 : Int) * (556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849 : Int) = (10386270501614965249044086481449155993495053742830508536101643801817565251260768596566299078233833023331693837890625 : Int) * 157111758358211996379255943354127413421168296462833242615913426377886730049804621107531275450072321 * 3540398697433016876840769 := rfl
  have hBridge15 : (q11EdgeS004G036082F01LogP4 * (q11EdgeS004G036082F01LogY ^ 2)) = N3.frac (10386270501614965249044086481449155993495053742830508536101643801817565251260768596566299078233833023331693837890625) (556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10386270501614965249044086481449155993495053742830508536101643801817565251260768596566299078233833023331693837890625 : Int) * 556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849 = (10386270501614965249044086481449155993495053742830508536101643801817565251260768596566299078233833023331693837890625 : Int) * 556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849 := rfl
  have hBridge19 : (q11EdgeS004G036082F01LogP4 * (q11EdgeS004G036082F01LogY ^ 2)) = q11EdgeS004G036082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 4 q11EdgeS004G036082F01LogP4 q11EdgeS004G036082F01LogP5 q11EdgeS004G036082F01LogP4_exact hBridge19
theorem q11EdgeS004G036082F01LogP6_exact : (q11EdgeS004G036082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F01LogP6 := by
  have hBridge1 : q11EdgeS004G036082F01LogP6 = N3.frac (1046529693184357404673478008442727043877463159343394495092605825079088803095710789266819227273245328006528707897468818793315950136962890625) (1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881) := rfl
  have hBridge2 : q11EdgeS004G036082F01LogP5 = N3.frac (10386270501614965249044086481449155993495053742830508536101643801817565251260768596566299078233833023331693837890625) (556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849) := rfl
  have hBridge3 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hInt4 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge8 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge10 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge9.trans hBridge8
  have hInt11 : (556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10386270501614965249044086481449155993495053742830508536101643801817565251260768596566299078233833023331693837890625 : Int) * (100760873984712038332225 : Int) * (1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881 : Int) = (1046529693184357404673478008442727043877463159343394495092605825079088803095710789266819227273245328006528707897468818793315950136962890625 : Int) * 556238264642824654150121003261402765827712403518225640344944914488328351019466448584013594069775168275809510342371051254849 * 3540398697433016876840769 := rfl
  have hBridge15 : (q11EdgeS004G036082F01LogP5 * (q11EdgeS004G036082F01LogY ^ 2)) = N3.frac (1046529693184357404673478008442727043877463159343394495092605825079088803095710789266819227273245328006528707897468818793315950136962890625) (1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046529693184357404673478008442727043877463159343394495092605825079088803095710789266819227273245328006528707897468818793315950136962890625 : Int) * 1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881 = (1046529693184357404673478008442727043877463159343394495092605825079088803095710789266819227273245328006528707897468818793315950136962890625 : Int) * 1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881 := rfl
  have hBridge19 : (q11EdgeS004G036082F01LogP5 * (q11EdgeS004G036082F01LogY ^ 2)) = q11EdgeS004G036082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01LogY ^ 2) 5 q11EdgeS004G036082F01LogP5 q11EdgeS004G036082F01LogP6 q11EdgeS004G036082F01LogP5_exact hBridge19
def q11EdgeS004G036082F01LogPositive : QI := ⟨((1336966738361 : Rat) / 549755813888), ((1336966738565 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082F01LogPositive_exact : logPos q11EdgeS004G036082F01LogArgument q11EdgeS004G036082F01LogK = q11EdgeS004G036082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082F01LogArgument q11EdgeS004G036082F01LogK q11EdgeS004G036082F01LogDown q11EdgeS004G036082F01LogUp q11EdgeS004G036082F01LogY q11EdgeS004G036082F01LogH0 q11EdgeS004G036082F01LogP6 q11EdgeS004G036082F01LogPositive
    q11EdgeS004G036082F01LogDown_exact q11EdgeS004G036082F01LogUp_exact q11EdgeS004G036082F01LogY_exact q11EdgeS004G036082F01LogH0_exact q11EdgeS004G036082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F01LogDown = N3.frac (782083094111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082F01LogUp = N3.frac (24440096691) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G036082F01LogY = N3.frac (-317428533665) (1881594721887) := rfl
  have hBridge7 : q11EdgeS004G036082F01LogH0 = N3.frac (1601620400541125615370658190887362134962765929191097385644979120391288405258486014038399426572236562709755266837090475301524) (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199) := rfl
  have hBridge8 : q11EdgeS004G036082F01LogP6 = N3.frac (1046529693184357404673478008442727043877463159343394495092605825079088803095710789266819227273245328006528707897468818793315950136962890625) (1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (782083094111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782083094110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1881594721887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1881594721886 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-317428533665 : Int) * 1 < (0 : Int) * 1881594721887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317428533664 rfl
  have hBridge16 : q11EdgeS004G036082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082F01LogY) = N3.frac (317428533665) (1881594721887) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-317428533665) (1881594721887))
  have hInt18 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-317428533665 : Int) * (1601620400541125615370658190887362134962765929191097385644979120391288405258486014038399426572236562709755266837090475301524 : Int) * (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 : Int) = (-508400015231719476615678814999297027681074618275751262697500742455348179521317490734119734980401889300457433343108432009900662059805460 : Int) * 1881594721887 * 1586309125092499939613308046338074554397550187811236085428176237614862334388848760776631360865655109527308603568984109134199 := rfl
  have hBridge22 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0) = N3.frac (-508400015231719476615678814999297027681074618275751262697500742455348179521317490734119734980401889300457433343108432009900662059805460) (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-508400015231719476615678814999297027681074618275751262697500742455348179521317490734119734980401889300457433343108432009900662059805460 : Int) * (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 : Int) = (-1016800030463438953231357629998594055362149236551502525395001484910696359042634981468239469960803778600914866686216864019801324119610920 : Int) * 1 * 2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) = N3.frac (-1016800030463438953231357629998594055362149236551502525395001484910696359042634981468239469960803778600914866686216864019801324119610920) (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3705434322043896677453437664196751186982075576237382452848431584325842821549345944966327681325136566341101848430942341901149601206785871905555729821484614388447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317428533665 : Int) * (1046529693184357404673478008442727043877463159343394495092605825079088803095710789266819227273245328006528707897468818793315950136962890625 : Int) * (3705434322043896677453437664196751186982075576237382452848431584325842821549345944966327681325136566341101848430942341901149601206785871905555729821484614388447 : Int) = (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625 : Int) * 1881594721887 * 1969305227603858132087529119420351976028010642734226194049347011430136778328479708032177339585868909401790421897954632748814903780008560224212138881 := rfl
  have hBridge32 : ((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) = N3.frac (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625) (3705434322043896677453437664196751186982075576237382452848431584325842821549345944966327681325136566341101848430942341901149601206785871905555729821484614388447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1881594721887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-317428533665 : Int) * (-317428533665 : Int) * (3540398697433016876840769 : Int) = (100760873984712038332225 : Int) * 1881594721887 * 1881594721887 := rfl
  have hBridge37 : (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) = N3.frac (100760873984712038332225) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082F01LogY ^ 2) = (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogY) := pow_two q11EdgeS004G036082F01LogY
  have hBridge39 : (q11EdgeS004G036082F01LogY ^ 2) = N3.frac (100760873984712038332225) (3540398697433016876840769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3540398697433016876840769 - (100760873984712038332225 : Int) * 1) * (3540398697433016876840769 : Int) = (3439637823448304838508544 : Int) * 1 * 3540398697433016876840769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2)) = N3.frac (3439637823448304838508544) (3540398697433016876840769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3705434322043896677453437664196751186982075576237382452848431584325842821549345944966327681325136566341101848430942341901149601206785871905555729821484614388447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3540398697433016876840769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3599976481645073670819569580149894058271075814488034469878286148456065620898964065176717423712017550838690205374134040013486847179212872829221371273780523958272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3439637823448304838508544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625 : Int) * 3540398697433016876840769 * (3599976481645073670819569580149894058271075814488034469878286148456065620898964065176717423712017550838690205374134040013486847179212872829221371273780523958272 : Int) = (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625 : Int) * 3705434322043896677453437664196751186982075576237382452848431584325842821549345944966327681325136566341101848430942341901149601206785871905555729821484614388447 * (3439637823448304838508544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))) = N3.frac (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625) (3599976481645073670819569580149894058271075814488034469878286148456065620898964065176717423712017550838690205374134040013486847179212872829221371273780523958272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3599976481645073670819569580149894058271075814488034469878286148456065620898964065176717423712017550838690205374134040013486847179212872829221371273780523958272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625 : Int) * (1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136 : Int) = (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625 : Int) * 1 * 3599976481645073670819569580149894058271075814488034469878286148456065620898964065176717423712017550838690205374134040013486847179212872829221371273780523958272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2)))) = N3.frac (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625) (1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G036082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G036082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G036082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((24440096691 : Int) * 1099511627776 - (782083094111 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G036082F01LogUp - q11EdgeS004G036082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (782083094111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (782083094111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (782083094111 : Int) = (1 : Int) * 1099511627776 * (782083094111 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082F01LogUp - q11EdgeS004G036082F01LogDown) / q11EdgeS004G036082F01LogDown) = N3.frac (1) (782083094111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1016800030463438953231357629998594055362149236551502525395001484910696359042634981468239469960803778600914866686216864019801324119610920 : Int) * 1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136 - (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625 : Int) * 2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513) * (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) = (-4292292901369329466258000891083876005572488204445792745202822437921118752699535962340788306317059979021432291192269167391984250840225115598208436219716866094055 : Int) * 2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 * 1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) = N3.frac (-4292292901369329466258000891083876005572488204445792745202822437921118752699535962340788306317059979021432291192269167391984250840225115598208436219716866094055) (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4292292901369329466258000891083876005572488204445792745202822437921118752699535962340788306317059979021432291192269167391984250840225115598208436219716866094055 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952) * (6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 : Int) = (14611290347725006973245188467012987662782451153102650554853311499641640494237873165314424152710351029437353545269692234104236787979043011310175616872114414555326192532406784493 : Int) * 12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) + ((q11EdgeS004G036082F01LogK : Rat) * L2.lo)) = N3.frac (14611290347725006973245188467012987662782451153102650554853311499641640494237873165314424152710351029437353545269692234104236787979043011310175616872114414555326192532406784493) (6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1016800030463438953231357629998594055362149236551502525395001484910696359042634981468239469960803778600914866686216864019801324119610920 : Int) * 1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136 + (332198385944392915480787142335599335671863246610431958780878905438692641420991388487886247751974640754924365294620632314621876755032386287613525390625 : Int) * 2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513) * (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) = (-4292292896718552063036500074352856012874097505039707292656775014988814076557838982446908867486652510493787320623328053267295398435518841027755028193127510625305 : Int) * 2984790877055232717026266647773548699960729898468807379414927841128558922292177480147610279576734661381096755964004990445485623765513513 * 1799988240822536835409784790074947029135537907244017234939143074228032810449482032588358711856008775419345102687067020006743423589606436414610685636890261979136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) = N3.frac (-4292292896718552063036500074352856012874097505039707292656775014988814076557838982446908867486652510493787320623328053267295398435518841027755028193127510625305) (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (782083094111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4292292896718552063036500074352856012874097505039707292656775014988814076557838982446908867486652510493787320623328053267295398435518841027755028193127510625305 : Int) * 782083094111 + (1 : Int) * 12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952) * (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) = (-4292292896702441348228017756610635444862256366641906305299602695076822891118194115133940465747515801332359153105597655780476184543893316102194098233727299406873 : Int) * 12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 * 782083094111 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) + ((q11EdgeS004G036082F01LogUp - q11EdgeS004G036082F01LogDown) / q11EdgeS004G036082F01LogDown)) = N3.frac (-4292292896702441348228017756610635444862256366641906305299602695076822891118194115133940465747515801332359153105597655780476184543893316102194098233727299406873) (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4292292896702441348228017756610635444862256366641906305299602695076822891118194115133940465747515801332359153105597655780476184543893316102194098233727299406873 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952) * (6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 : Int) = (14611290349950352641122568268389459941425918966559178721013425217792317385640898722491601943953966024726940176099808390359601076867769091277771267471831815538560168514039459347 : Int) * 12599917685757757847868493530524629203948765350708120644574001519596229673146374228118510982992061427935415718809469140047203965127245054902274799458231833853952 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) + ((q11EdgeS004G036082F01LogUp - q11EdgeS004G036082F01LogDown) / q11EdgeS004G036082F01LogDown)) + ((q11EdgeS004G036082F01LogK : Rat) * L2.hi)) = N3.frac (14611290349950352641122568268389459941425918966559178721013425217792317385640898722491601943953966024726940176099808390359601076867769091277771267471831815538560168514039459347) (6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2673933476722 : Int) * 6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 ≤ (14611290347725006973245188467012987662782451153102650554853311499641640494237873165314424152710351029437353545269692234104236787979043011310175616872114414555326192532406784493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1894501077698495754890967829882670819582016299990784065209403045686360189657859211442622583324094361595499400687023403061242354575513138620579583249578889954959248884464877568 rfl
  have hInt115 : (14611290347725006973245188467012987662782451153102650554853311499641640494237873165314424152710351029437353545269692234104236787979043011310175616872114414555326192532406784493 : Int) * 1099511627776 < ((2673933476722 : Int)+1) * 6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4113607865171528853658385545802367367420530654501842432332978965534681333868510945855709146084199089682908515767992323050743789074181807145046751636128886045040751115535122431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) + ((q11EdgeS004G036082F01LogK : Rat) * L2.lo))) = N3.frac (2673933476722) 1099511627776 := root129_rdn_cert (2673933476722 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2673933477130 : Int)-1) * 6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 < (14611290349950352641122568268389459941425918966559178721013425217792317385640898722491601943953966024726940176099808390359601076867769091277771267471831815538560168514039459347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3387598981726220256532744405891265432596206809790633254578349781490670937633318079045051551644628657472078490987576883386804209304309335883691445434205874188389055714948022271 rfl
  have hInt119 : (14611290349950352641122568268389459941425918966559178721013425217792317385640898722491601943953966024726940176099808390359601076867769091277771267471831815538560168514039459347 : Int) * 1099511627776 ≤ (2673933477130 : Int) * 6008108942870024608549353375685038187002546954492626497542382011221041523526370157298331729408293451278407916455015726111986143649694945765626334885707776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2620509961143804352016608969793772754406340144701993242964032229730370585893052078253280177763664793806329425467438842725181934345385609881934889451501901811610944285051977728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) + ((q11EdgeS004G036082F01LogUp - q11EdgeS004G036082F01LogDown) / q11EdgeS004G036082F01LogDown)) + ((q11EdgeS004G036082F01LogK : Rat) * L2.hi))) = N3.frac (2673933477130) 1099511627776 := root129_rup_cert (2673933477130 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082F01LogPositive.lo = N3.frac (1336966738361) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G036082F01LogPositive.hi = N3.frac (1336966738565) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2673933476722 : Int) * 549755813888 = (1336966738361 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) + ((q11EdgeS004G036082F01LogK : Rat) * L2.lo))) = q11EdgeS004G036082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2673933477130 : Int) * 549755813888 = (1336966738565 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082F01LogY * q11EdgeS004G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F01LogY) * q11EdgeS004G036082F01LogP6) / ((1 : Rat) - (q11EdgeS004G036082F01LogY ^ 2))))) + ((q11EdgeS004G036082F01LogUp - q11EdgeS004G036082F01LogDown) / q11EdgeS004G036082F01LogDown)) + ((q11EdgeS004G036082F01LogK : Rat) * L2.hi))) = q11EdgeS004G036082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082F01LogValue : QI := ⟨((1336966738361 : Rat) / 549755813888), ((1336966738565 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082F01LogValue_exact : logI q11EdgeS004G036082F01LogArgument = q11EdgeS004G036082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082F01LogArgument q11EdgeS004G036082F01LogK q11EdgeS004G036082F01LogPositive q11EdgeS004G036082F01LogValue q11EdgeS004G036082F01LogK_exact q11EdgeS004G036082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F01LogArgument = N3.frac (485229373651469194314249629745881) (42635761986558428646282376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42635761986558428646282376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42635761986558428646282376562499 rfl
  have hInt7 : (0 : Int) * 42635761986558428646282376562500 < (485229373651469194314249629745881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485229373651469194314249629745880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F01LogPositive.lo = N3.frac (1336966738361) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G036082F01LogPositive.hi = N3.frac (1336966738565) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G036082F01LogValue.lo = N3.frac (1336966738361) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G036082F01LogValue.hi = N3.frac (1336966738565) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1336966738361 : Int) * 549755813888 = (1336966738361 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G036082F01LogPositive.lo = q11EdgeS004G036082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1336966738565 : Int) * 549755813888 = (1336966738565 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G036082F01LogPositive.hi = q11EdgeS004G036082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082F01AtanMagnitude : Rat := ((21004481737656859 : Rat) / 6636348437500000)
def q11EdgeS004G036082F01AtanReduced : Rat := ((6636348437500000 : Rat) / 21004481737656859)
def q11EdgeS004G036082F01AtanRatio : Rat := ((5540912012343141 : Rat) / 90654275388127436)
def q11EdgeS004G036082F01AtanDown : Rat := ((67203638879 : Rat) / 1099511627776)
def q11EdgeS004G036082F01AtanUp : Rat := ((2100113715 : Rat) / 34359738368)
def q11EdgeS004G036082F01AtanIndex : Nat := 1
theorem q11EdgeS004G036082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082F01AtanArgument = q11EdgeS004G036082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082F01AtanArgument = N3.frac (21004481737656859) (6636348437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (0 : Int) * 6636348437500000 ≤ (21004481737656859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21004481737656859 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082F01AtanMagnitude = N3.frac (21004481737656859) (6636348437500000) := rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21004481737656859 : Int) * 6636348437500000 = (21004481737656859 : Int) * 6636348437500000 := rfl
  have hBridge11 : q11EdgeS004G036082F01AtanArgument = q11EdgeS004G036082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082F01AtanMagnitude = q11EdgeS004G036082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G036082F01AtanMagnitude = N3.frac (21004481737656859) (6636348437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (1 : Int) * 6636348437500000 < (21004481737656859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14368133300156858 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6636348437500000 * (21004481737656859 : Int) = (6636348437500000 : Int) * 1 * (21004481737656859 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082F01AtanMagnitude) = N3.frac (6636348437500000) (21004481737656859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082F01AtanReduced = N3.frac (6636348437500000) (21004481737656859) := rfl
  have hInt14 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6636348437500000 : Int) * 21004481737656859 = (6636348437500000 : Int) * 21004481737656859 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082F01AtanMagnitude) = q11EdgeS004G036082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082F01AtanIndex_exact : atIdx q11EdgeS004G036082F01AtanReduced = q11EdgeS004G036082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G036082F01AtanReduced = N3.frac (6636348437500000) (21004481737656859) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (21004481737656859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21004481737656858 rfl
  have hInt12 : (1 : Int) * 21004481737656859 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32086305762343141 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (21004481737656859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21004481737656858 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6636348437500000 : Int) * 8 < (3 : Int) * 21004481737656859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9922657712970576 rfl
  have hBridge25 : q11EdgeS004G036082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G036082F01AtanIndex]
theorem q11EdgeS004G036082F01AtanRatio_exact : (q11EdgeS004G036082F01AtanReduced - (q11EdgeS004G036082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082F01AtanReduced * ((q11EdgeS004G036082F01AtanIndex : Rat) / 4)) = q11EdgeS004G036082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G036082F01AtanReduced = N3.frac (6636348437500000) (21004481737656859) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G036082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G036082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84017926950627436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6636348437500000 : Int) * 4 - (1 : Int) * 21004481737656859) * (84017926950627436 : Int) = (5540912012343141 : Int) * 21004481737656859 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082F01AtanReduced - ((q11EdgeS004G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5540912012343141) (84017926950627436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6636348437500000 : Int) * (1 : Int) * (21004481737656859 : Int) = (1659087109375000 : Int) * 21004481737656859 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082F01AtanReduced * ((q11EdgeS004G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1659087109375000) (21004481737656859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 21004481737656859 + (1659087109375000 : Int) * 1) * (21004481737656859 : Int) = (22663568847031859 : Int) * 1 * 21004481737656859 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082F01AtanReduced * ((q11EdgeS004G036082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22663568847031859) (21004481737656859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (84017926950627436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21004481737656859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90654275388127436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22663568847031859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5540912012343141 : Int) * 21004481737656859 * (90654275388127436 : Int) = (5540912012343141 : Int) * 84017926950627436 * (22663568847031859 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082F01AtanReduced - ((q11EdgeS004G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F01AtanReduced * ((q11EdgeS004G036082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5540912012343141) (90654275388127436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082F01AtanRatio = N3.frac (5540912012343141) (90654275388127436) := rfl
  have hInt35 : (90654275388127436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (90654275388127436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5540912012343141 : Int) * 90654275388127436 = (5540912012343141 : Int) * 90654275388127436 := rfl
  have hBridge38 : ((q11EdgeS004G036082F01AtanReduced - ((q11EdgeS004G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F01AtanReduced * ((q11EdgeS004G036082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082F01AtanDown_exact : rdn q11EdgeS004G036082F01AtanRatio = q11EdgeS004G036082F01AtanDown := by
  have hBridge1 : q11EdgeS004G036082F01AtanRatio = N3.frac (5540912012343141) (90654275388127436) := rfl
  have hInt2 : 0 < (90654275388127436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67203638879 : Int) * 90654275388127436 ≤ (5540912012343141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33864991802500172 rfl
  have hInt4 : (5540912012343141 : Int) * 1099511627776 < ((67203638879 : Int)+1) * 90654275388127436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56789283585627263 rfl
  have hBridge5 : (rdn q11EdgeS004G036082F01AtanRatio) = N3.frac (67203638879) 1099511627776 := root129_rdn_cert (67203638879 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67203638879 : Int) * 1099511627776 = (67203638879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082F01AtanRatio) = q11EdgeS004G036082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082F01AtanUp_exact : rup q11EdgeS004G036082F01AtanRatio = q11EdgeS004G036082F01AtanUp := by
  have hBridge1 : q11EdgeS004G036082F01AtanRatio = N3.frac (5540912012343141) (90654275388127436) := rfl
  have hInt2 : 0 < (90654275388127436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67203638880 : Int)-1) * 90654275388127436 < (5540912012343141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33864991802500171 rfl
  have hInt4 : (5540912012343141 : Int) * 1099511627776 ≤ (67203638880 : Int) * 90654275388127436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56789283585627264 rfl
  have hBridge5 : (rup q11EdgeS004G036082F01AtanRatio) = N3.frac (67203638880) 1099511627776 := root129_rup_cert (67203638880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F01AtanUp = N3.frac (2100113715) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67203638880 : Int) * 34359738368 = (2100113715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082F01AtanRatio) = q11EdgeS004G036082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082F01AtanH0 : Rat := ((8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G036082F01AtanH1 : Rat := ((2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G036082F01AtanH2 : Rat := ((1221167172426972371541803758729937546526838266989049530709495495560513084293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G036082F01AtanH3 : Rat := ((144269534295006455773655130545005253154759783375295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G036082F01AtanH4 : Rat := ((13257537054053709558378167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G036082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F01AtanP1 : Rat := ((4516329078579040376641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G036082F01AtanP2 : Rat := ((20397228346018603865054928291776551138442881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G036082F01AtanP3 : Rat := ((92120595501540484948621854566169690201327128016609681148505142721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G036082F01AtanP4 : Rat := ((416046924199624830283287430503839037140384205522537517272090705379509676533293299580161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G036082F01AtanP5 : Rat := ((1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G036082F01AtanP6 : Rat := ((8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G036082F01AtanH6_exact : hsum (-q11EdgeS004G036082F01AtanDown ^ 2) 6 0 = q11EdgeS004G036082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge8 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (-4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082F01AtanH5_exact : hsum (-q11EdgeS004G036082F01AtanDown ^ 2) 5 1 = q11EdgeS004G036082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge8 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (-4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4516329078579040376641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH6)) = q11EdgeS004G036082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F01AtanDown ^ 2) 5 0 q11EdgeS004G036082F01AtanH6 q11EdgeS004G036082F01AtanH5 q11EdgeS004G036082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_818a9d63b736fd57 : q11EdgeS004G036082F01AtanH4 = N3.frac (13257537054053709558378167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanH4_exact : hsum (-q11EdgeS004G036082F01AtanDown ^ 2) 4 2 = q11EdgeS004G036082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge8 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (-4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F01AtanH4 = N3.frac (13257537054053709558378167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_818a9d63b736fd57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4516329078579040376641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4516329078579040376641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH5) = N3.frac (-4516329078579040376641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4516329078579040376641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257537054053709558378167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH5)) = N3.frac (13257537054053709558378167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257537054053709558378167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257537054053709558378167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH5)) = q11EdgeS004G036082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F01AtanDown ^ 2) 4 1 q11EdgeS004G036082F01AtanH5 q11EdgeS004G036082F01AtanH4 q11EdgeS004G036082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d057ec997390c7a0 : q11EdgeS004G036082F01AtanH3 = N3.frac (144269534295006455773655130545005253154759783375295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanH3_exact : hsum (-q11EdgeS004G036082F01AtanDown ^ 2) 3 3 = q11EdgeS004G036082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge8 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (-4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F01AtanH3 = N3.frac (144269534295006455773655130545005253154759783375295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d057ec997390c7a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F01AtanH4 = N3.frac (13257537054053709558378167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_818a9d63b736fd57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4516329078579040376641 : Int) * (13257537054053709558378167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-59875400107561875501381127700966541596791197047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH4) = N3.frac (-59875400107561875501381127700966541596791197047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-59875400107561875501381127700966541596791197047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144269534295006455773655130545005253154759783375295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH4)) = N3.frac (144269534295006455773655130545005253154759783375295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144269534295006455773655130545005253154759783375295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144269534295006455773655130545005253154759783375295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH4)) = q11EdgeS004G036082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F01AtanDown ^ 2) 3 2 q11EdgeS004G036082F01AtanH4 q11EdgeS004G036082F01AtanH3 q11EdgeS004G036082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a18cae8850b8140 : q11EdgeS004G036082F01AtanH2 = N3.frac (1221167172426972371541803758729937546526838266989049530709495495560513084293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanH2_exact : hsum (-q11EdgeS004G036082F01AtanDown ^ 2) 2 4 = q11EdgeS004G036082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge8 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (-4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F01AtanH2 = N3.frac (1221167172426972371541803758729937546526838266989049530709495495560513084293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a18cae8850b8140
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F01AtanH3 = N3.frac (144269534295006455773655130545005253154759783375295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d057ec997390c7a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4516329078579040376641 : Int) * (144269534295006455773655130545005253154759783375295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-651568692889593771884281856980996988321614709150881453755520387054484095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH3) = N3.frac (-651568692889593771884281856980996988321614709150881453755520387054484095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-651568692889593771884281856980996988321614709150881453755520387054484095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221167172426972371541803758729937546526838266989049530709495495560513084293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH3)) = N3.frac (1221167172426972371541803758729937546526838266989049530709495495560513084293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221167172426972371541803758729937546526838266989049530709495495560513084293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221167172426972371541803758729937546526838266989049530709495495560513084293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH3)) = q11EdgeS004G036082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F01AtanDown ^ 2) 2 3 q11EdgeS004G036082F01AtanH3 q11EdgeS004G036082F01AtanH2 q11EdgeS004G036082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_566f2a71b904adab : q11EdgeS004G036082F01AtanH1 = N3.frac (2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanH1_exact : hsum (-q11EdgeS004G036082F01AtanDown ^ 2) 1 5 = q11EdgeS004G036082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge8 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (-4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F01AtanH1 = N3.frac (2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_566f2a71b904adab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F01AtanH2 = N3.frac (1221167172426972371541803758729937546526838266989049530709495495560513084293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a18cae8850b8140
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4516329078579040376641 : Int) * (1221167172426972371541803758729937546526838266989049530709495495560513084293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5515192810638080252560607080206580328834630101349079794657779434594595718896393411590227301199813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH2) = N3.frac (-5515192810638080252560607080206580328834630101349079794657779434594595718896393411590227301199813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5515192810638080252560607080206580328834630101349079794657779434594595718896393411590227301199813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH2)) = N3.frac (2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH2)) = q11EdgeS004G036082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F01AtanDown ^ 2) 1 4 q11EdgeS004G036082F01AtanH2 q11EdgeS004G036082F01AtanH1 q11EdgeS004G036082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b632793776723e34 : q11EdgeS004G036082F01AtanH0 = N3.frac (8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanH0_exact : hsum (-q11EdgeS004G036082F01AtanDown ^ 2) 0 6 = q11EdgeS004G036082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge8 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (-4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F01AtanH0 = N3.frac (8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b632793776723e34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F01AtanH1 = N3.frac (2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_566f2a71b904adab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4516329078579040376641 : Int) * (2461549833678013064913689463545626112037289093220584869494175277600069187557743441864930983110545467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11117169092211410837147104875901473718638467135206616454638427780380127610476087303489484980998800704962990082950635236347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH1) = N3.frac (-11117169092211410837147104875901473718638467135206616454638427780380127610476087303489484980998800704962990082950635236347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11117169092211410837147104875901473718638467135206616454638427780380127610476087303489484980998800704962990082950635236347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH1)) = N3.frac (8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F01AtanDown ^ 2)) * q11EdgeS004G036082F01AtanH1)) = q11EdgeS004G036082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F01AtanDown ^ 2) 0 5 q11EdgeS004G036082F01AtanH1 q11EdgeS004G036082F01AtanH0 q11EdgeS004G036082F01AtanH1_exact hBridge33
theorem q11EdgeS004G036082F01AtanP0_exact : (q11EdgeS004G036082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f5195c6da3abf7c : q11EdgeS004G036082F01AtanP1 = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanP1_exact : (q11EdgeS004G036082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G036082F01AtanP1 = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f5195c6da3abf7c
  have hBridge2 : q11EdgeS004G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge10 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4516329078579040376641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F01AtanP0 * (q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4516329078579040376641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4516329078579040376641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F01AtanP0 * (q11EdgeS004G036082F01AtanDown ^ 2)) = q11EdgeS004G036082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01AtanDown ^ 2) 0 q11EdgeS004G036082F01AtanP0 q11EdgeS004G036082F01AtanP1 q11EdgeS004G036082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf01912c27bc371e : q11EdgeS004G036082F01AtanP2 = N3.frac (20397228346018603865054928291776551138442881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanP2_exact : (q11EdgeS004G036082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G036082F01AtanP2 = N3.frac (20397228346018603865054928291776551138442881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf01912c27bc371e
  have hBridge2 : q11EdgeS004G036082F01AtanP1 = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f5195c6da3abf7c
  have hBridge3 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge10 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4516329078579040376641 : Int) * (4516329078579040376641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20397228346018603865054928291776551138442881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F01AtanP1 * (q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (20397228346018603865054928291776551138442881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20397228346018603865054928291776551138442881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20397228346018603865054928291776551138442881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F01AtanP1 * (q11EdgeS004G036082F01AtanDown ^ 2)) = q11EdgeS004G036082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01AtanDown ^ 2) 1 q11EdgeS004G036082F01AtanP1 q11EdgeS004G036082F01AtanP2 q11EdgeS004G036082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b5988f038fdd61bd : q11EdgeS004G036082F01AtanP3 = N3.frac (92120595501540484948621854566169690201327128016609681148505142721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanP3_exact : (q11EdgeS004G036082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G036082F01AtanP3 = N3.frac (92120595501540484948621854566169690201327128016609681148505142721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5988f038fdd61bd
  have hBridge2 : q11EdgeS004G036082F01AtanP2 = N3.frac (20397228346018603865054928291776551138442881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf01912c27bc371e
  have hBridge3 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge10 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20397228346018603865054928291776551138442881 : Int) * (4516329078579040376641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (92120595501540484948621854566169690201327128016609681148505142721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F01AtanP2 * (q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (92120595501540484948621854566169690201327128016609681148505142721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92120595501540484948621854566169690201327128016609681148505142721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (92120595501540484948621854566169690201327128016609681148505142721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F01AtanP2 * (q11EdgeS004G036082F01AtanDown ^ 2)) = q11EdgeS004G036082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01AtanDown ^ 2) 2 q11EdgeS004G036082F01AtanP2 q11EdgeS004G036082F01AtanP3 q11EdgeS004G036082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bafca2360bc71663 : q11EdgeS004G036082F01AtanP4 = N3.frac (416046924199624830283287430503839037140384205522537517272090705379509676533293299580161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanP4_exact : (q11EdgeS004G036082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G036082F01AtanP4 = N3.frac (416046924199624830283287430503839037140384205522537517272090705379509676533293299580161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bafca2360bc71663
  have hBridge2 : q11EdgeS004G036082F01AtanP3 = N3.frac (92120595501540484948621854566169690201327128016609681148505142721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5988f038fdd61bd
  have hBridge3 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge10 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92120595501540484948621854566169690201327128016609681148505142721 : Int) * (4516329078579040376641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (416046924199624830283287430503839037140384205522537517272090705379509676533293299580161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F01AtanP3 * (q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (416046924199624830283287430503839037140384205522537517272090705379509676533293299580161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416046924199624830283287430503839037140384205522537517272090705379509676533293299580161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (416046924199624830283287430503839037140384205522537517272090705379509676533293299580161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F01AtanP3 * (q11EdgeS004G036082F01AtanDown ^ 2)) = q11EdgeS004G036082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01AtanDown ^ 2) 3 q11EdgeS004G036082F01AtanP3 q11EdgeS004G036082F01AtanP4 q11EdgeS004G036082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1db5066b6ae351a5 : q11EdgeS004G036082F01AtanP5 = N3.frac (1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanP5_exact : (q11EdgeS004G036082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G036082F01AtanP5 = N3.frac (1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1db5066b6ae351a5
  have hBridge2 : q11EdgeS004G036082F01AtanP4 = N3.frac (416046924199624830283287430503839037140384205522537517272090705379509676533293299580161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bafca2360bc71663
  have hBridge3 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge10 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (416046924199624830283287430503839037140384205522537517272090705379509676533293299580161 : Int) * (4516329078579040376641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F01AtanP4 * (q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F01AtanP4 * (q11EdgeS004G036082F01AtanDown ^ 2)) = q11EdgeS004G036082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01AtanDown ^ 2) 4 q11EdgeS004G036082F01AtanP4 q11EdgeS004G036082F01AtanP5 q11EdgeS004G036082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8f126564c48aa3f0 : q11EdgeS004G036082F01AtanP6 = N3.frac (8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanP6_exact : (q11EdgeS004G036082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G036082F01AtanP6 = N3.frac (8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8f126564c48aa3f0
  have hBridge2 : q11EdgeS004G036082F01AtanP5 = N3.frac (1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1db5066b6ae351a5
  have hBridge3 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67203638879 : Int) * (67203638879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516329078579040376641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F01AtanDown ^ 2) = (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanDown) := pow_two q11EdgeS004G036082F01AtanDown
  have hBridge10 : (q11EdgeS004G036082F01AtanDown ^ 2) = N3.frac (4516329078579040376641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1879004821816135465388106339014522890555243223955571231559088166774295022430153411940188547586576072611419201 : Int) * (4516329078579040376641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F01AtanP5 * (q11EdgeS004G036082F01AtanDown ^ 2)) = N3.frac (8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F01AtanP5 * (q11EdgeS004G036082F01AtanDown ^ 2)) = q11EdgeS004G036082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F01AtanDown ^ 2) 5 q11EdgeS004G036082F01AtanP5 q11EdgeS004G036082F01AtanP6 q11EdgeS004G036082F01AtanP5_exact hBridge19
def q11EdgeS004G036082F01AtanSeries : QI := ⟨((726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677 : Rat) / (3465 * 2 ^ 520)), ((726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G036082F01AtanShifted : QI := ⟨((347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973 : Rat) / (330448150634765625 * 2 ^ 520)), ((347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G036082F01AtanPositive : QI := ⟨((1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029 : Rat) / (330448150634765625 * 2 ^ 520)), ((1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G036082F01AtanValue : QI := ⟨((1390631798445 : Rat) / 1099511627776), ((1390631798447 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c6884318c9140a81 : q11EdgeS004G036082F01AtanSeries.lo = N3.frac (726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77e028447dececbf : q11EdgeS004G036082F01AtanSeries.hi = N3.frac (726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanSeries_exact : atser q11EdgeS004G036082F01AtanRatio = q11EdgeS004G036082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082F01AtanRatio q11EdgeS004G036082F01AtanDown q11EdgeS004G036082F01AtanUp q11EdgeS004G036082F01AtanH0 q11EdgeS004G036082F01AtanP6 q11EdgeS004G036082F01AtanSeries
    q11EdgeS004G036082F01AtanDown_exact q11EdgeS004G036082F01AtanUp_exact q11EdgeS004G036082F01AtanH0_exact q11EdgeS004G036082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F01AtanDown = N3.frac (67203638879) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082F01AtanUp = N3.frac (2100113715) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G036082F01AtanH0 = N3.frac (8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b632793776723e34
  have hBridge7 : q11EdgeS004G036082F01AtanP6 = N3.frac (8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8f126564c48aa3f0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67203638879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67203638879 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67203638879 : Int) * (8936378658478926852320612826114534670833792105018052855503596242632963882677878652088231664134678785220441500802619429311493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (600557164250420271614810627494176808711839298455794467876998449575726968912933880416720800002200169102616953028884024784718643176336347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanH0) = N3.frac (600557164250420271614810627494176808711839298455794467876998449575726968912933880416720800002200169102616953028884024784718643176336347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67203638879 : Int) * (8486204115558441031654037387776822508695985505029036591207178242540740710487478090171593509033098242353077692964341416584579283841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (570303796835473056511494136670518068520483847076989813484764353284293814152774365623316369325040758737625856492206039584213367751395004054239 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanP6) = N3.frac (570303796835473056511494136670518068520483847076989813484764353284293814152774365623316369325040758737625856492206039584213367751395004054239) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (570303796835473056511494136670518068520483847076989813484764353284293814152774365623316369325040758737625856492206039584213367751395004054239 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (43869522833497927423961087436193697578498757467460754883443411791099524165598028124870489948080058364432758191708156891093335980876538773403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanP6) / (13 : Rat)) = N3.frac (43869522833497927423961087436193697578498757467460754883443411791099524165598028124870489948080058364432758191708156891093335980876538773403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((600557164250420271614810627494176808711839298455794467876998449575726968912933880416720800002200169102616953028884024784718643176336347 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (43869522833497927423961087436193697578498757467460754883443411791099524165598028124870489948080058364432758191708156891093335980876538773403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanH0) - ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanP6) / (13 : Rat))) = N3.frac (726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((600557164250420271614810627494176808711839298455794467876998449575726968912933880416720800002200169102616953028884024784718643176336347 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (43869522833497927423961087436193697578498757467460754883443411791099524165598028124870489948080058364432758191708156891093335980876538773403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (726029062016876954191151205160791628098962716723060465971580424397909804354394961715552285070366370941697080861685868773138834372637159919098184603686724020467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanH0) + ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanP6) / (13 : Rat))) = N3.frac (726029062016876954191151205160791628098962716723060465971580424397909804354394961715552285070366370941697080861685868773138834372637159919098184603686724020467) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2100113715 : Int) * 1099511627776 - (67203638879 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G036082F01AtanUp - q11EdgeS004G036082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((726029062016876954191151205160791628098962716723060465971580424397909804354394961715552285070366370941697080861685868773138834372637159919098184603686724020467 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanH0) + ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F01AtanUp - q11EdgeS004G036082F01AtanDown)) = N3.frac (726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082F01AtanSeries.lo = N3.frac (726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6884318c9140a81
  have hBridge52 : q11EdgeS004G036082F01AtanSeries.hi = N3.frac (726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77e028447dececbf
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanH0) - ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanP6) / (13 : Rat))) = q11EdgeS004G036082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanH0) + ((q11EdgeS004G036082F01AtanDown * q11EdgeS004G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F01AtanUp - q11EdgeS004G036082F01AtanDown)) = q11EdgeS004G036082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cddb16d2b28f2f14 : q11EdgeS004G036082F01AtanShifted.lo = N3.frac (347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9cef76587a20292 : q11EdgeS004G036082F01AtanShifted.hi = N3.frac (347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanShifted_exact : atanS q11EdgeS004G036082F01AtanReduced = q11EdgeS004G036082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082F01AtanReduced q11EdgeS004G036082F01AtanRatio q11EdgeS004G036082F01AtanIndex q11EdgeS004G036082F01AtanSeries q11EdgeS004G036082F01AtanShifted
    q11EdgeS004G036082F01AtanIndex_exact q11EdgeS004G036082F01AtanRatio_exact q11EdgeS004G036082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082F01AtanSeries.lo = N3.frac (726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6884318c9140a81
  have hBridge9 : q11EdgeS004G036082F01AtanSeries.hi = N3.frac (726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77e028447dececbf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (726029062016876650175357969020154580048626783900736246975191174894878462091551249395849817476031465589201740666881403254124565835109904642279837129273024337677 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G036082F01AtanSeries.lo) = N3.frac (347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (726029062027693812917996118242528862500196037972479358535914549435636783219496874790562772944083231588812080541754669089474508320969887154826918512273019480307 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G036082F01AtanSeries.hi) = N3.frac (347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082F01AtanShifted.lo = N3.frac (347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cddb16d2b28f2f14
  have hBridge21 : q11EdgeS004G036082F01AtanShifted.hi = N3.frac (347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9cef76587a20292
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G036082F01AtanSeries.lo) = q11EdgeS004G036082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G036082F01AtanSeries.hi) = q11EdgeS004G036082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a23762d03aaeb1f0 : q11EdgeS004G036082F01AtanPositive.lo = N3.frac (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aeeb4f1f8a898f49 : q11EdgeS004G036082F01AtanPositive.hi = N3.frac (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F01AtanPositive_exact : atanP q11EdgeS004G036082F01AtanMagnitude = q11EdgeS004G036082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082F01AtanMagnitude q11EdgeS004G036082F01AtanReduced q11EdgeS004G036082F01AtanShifted q11EdgeS004G036082F01AtanPositive
    q11EdgeS004G036082F01AtanReduced_exact q11EdgeS004G036082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F01AtanMagnitude = N3.frac (21004481737656859) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (1 : Int) * 6636348437500000 < (21004481737656859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14368133300156858 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082F01AtanShifted.lo = N3.frac (347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cddb16d2b28f2f14
  have hBridge24 : q11EdgeS004G036082F01AtanShifted.hi = N3.frac (347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9cef76587a20292
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (347101638204533175746937969711369510317523605400836226194690456525485845138047029695617752223742073684106576736337843201940861851631837555835161896518520039222483552848476291 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F01AtanShifted.hi) = N3.frac (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (347101638203501570716265450684162436618146398565989716351001304012386663545916612703354829688940147622455822853952092825397218452886161163695182622587110841087053311451694973 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F01AtanShifted.lo) = N3.frac (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082F01AtanPositive.lo = N3.frac (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a23762d03aaeb1f0
  have hBridge46 : q11EdgeS004G036082F01AtanPositive.hi = N3.frac (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aeeb4f1f8a898f49
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F01AtanShifted.hi) = q11EdgeS004G036082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F01AtanShifted.lo) = q11EdgeS004G036082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082F01AtanValue_exact : atanI q11EdgeS004G036082F01AtanArgument = q11EdgeS004G036082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082F01AtanArgument q11EdgeS004G036082F01AtanMagnitude q11EdgeS004G036082F01AtanPositive q11EdgeS004G036082F01AtanValue
    q11EdgeS004G036082F01AtanMagnitude_exact q11EdgeS004G036082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F01AtanArgument = N3.frac (21004481737656859) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (0 : Int) * 6636348437500000 ≤ (21004481737656859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21004481737656859 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F01AtanPositive.lo = N3.frac (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a23762d03aaeb1f0
  have hBridge10 : q11EdgeS004G036082F01AtanPositive.hi = N3.frac (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aeeb4f1f8a898f49
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1390631798445 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 610890275321565084106195628176486053101763631681121859766926653966989742482793471238502280182125937598173033530573592055542409008399116312347728581091801851765938243453845504 rfl
  have hInt13 : (1434542437061658895789444232432122678677048149517004278258215876295484705183853097428121166830095414891791640648112394829615231645270631321634359024913398741045587195778140029 : Int) * 1099511627776 < ((1390631798445 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 523339570314448073853374601774277053141302837272800089789033805078320617971426262028550806808799852854609202519625972549151370384750172380630606228626982148234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS004G036082F01AtanPositive.lo) = N3.frac (1390631798445) 1099511627776 := root129_rdn_cert (1390631798445 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1390631798447 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 610922162417698248978277219024960082925786856467667516809024963296056704513236578793189115239007868924891576350870691649444276819979987899510823555764628708716702187957256191 rfl
  have hInt17 : (1434542437062690500825787900687509818166223207501604603633120361153353496523763316715610641167168439619777659965452774158422786224267305536797807195810554382645909111223515267 : Int) * 1099511627776 ≤ (1390631798447 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 523307683218314908981293010925803023317279612486254432746935495749253655940983154473863971751917921527890659699328872955249502573169300793467511253954155291283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS004G036082F01AtanPositive.hi) = N3.frac (1390631798447) 1099511627776 := root129_rup_cert (1390631798447 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082F01AtanValue.lo = N3.frac (1390631798445) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G036082F01AtanValue.hi = N3.frac (1390631798447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1390631798445 : Int) * 1099511627776 = (1390631798445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082F01AtanPositive.lo) = q11EdgeS004G036082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1390631798447 : Int) * 1099511627776 = (1390631798447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082F01AtanPositive.hi) = q11EdgeS004G036082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082F01 : EV := ⟨⟨((1088606069871 : Rat) / 549755813888), ((2177212140401 : Rat) / 1099511627776)⟩, ⟨((1336966738361 : Rat) / 1099511627776), ((1336966738565 : Rat) / 1099511627776)⟩, ⟨((1390631798445 : Rat) / 1099511627776), ((1390631798447 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G036082F01AtU_exact : edge q11EdgeS004G036082F01U q11EdgeS004G036082Y = q11EdgeS004G036082F01 := by
  refine q11Edge082_exact q11EdgeS004G036082F01U q11EdgeS004G036082Y q11EdgeS004G036082F01LogArgument q11EdgeS004G036082F01AtanArgument q11EdgeS004G036082F01LogValue q11EdgeS004G036082F01AtanValue q11EdgeS004G036082F01
    q11EdgeS004G036082F01LogArgument_exact q11EdgeS004G036082F01AtanArgument_exact q11EdgeS004G036082F01LogValue_exact q11EdgeS004G036082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F01U = N3.frac (21004481737656859) (6529606572111250) := rfl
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
  have hInt18 : (0 : Int) * 6529606572111250 ≤ (21004481737656859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21004481737656859 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082F01LogValue.lo = N3.frac (1336966738361) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G036082F01LogValue.hi = N3.frac (1336966738565) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1336966738361 : Int) * (1099511627776 : Int) = (1336966738361 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.lo) = N3.frac (1336966738361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1336966738565 : Int) * (1099511627776 : Int) = (1336966738565 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.hi) = N3.frac (1336966738565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082F01AtanValue.lo = N3.frac (1390631798445) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G036082F01AtanValue.hi = N3.frac (1390631798447) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1336966738361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (237455110585 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.lo) - (1 : Rat)) = N3.frac (237455110585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1435875670167781602492416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21004481737656859 : Int) * (237455110585 : Int) * (1435875670167781602492416000 : Int) = (997524306759184482525750503 : Int) * 6529606572111250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.lo) - (1 : Rat))) = N3.frac (997524306759184482525750503) (1435875670167781602492416000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (1390631798445 : Int) * (358968917541945400623104 : Int) = (461435858137414533984375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082F01AtanValue.lo) = N3.frac (461435858137414533984375) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1435875670167781602492416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1435875670167781602492416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((997524306759184482525750503 : Int) * 358968917541945400623104 + (461435858137414533984375 : Int) * 1435875670167781602492416000) * (1435875670167781602492416000 : Int) = (2843267739308842618463250503 : Int) * 1435875670167781602492416000 * 358968917541945400623104 := rfl
  have hBridge57 : ((q11EdgeS004G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F01AtanValue.lo)) = N3.frac (2843267739308842618463250503) (1435875670167781602492416000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1336966738565 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (237455110789 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.hi) - (1 : Rat)) = N3.frac (237455110789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (21004481737656859 : Int) * (237455110789 : Int) * (7179378350838908012462080000 : Int) = (4987621538080836687110751751 : Int) * 6529606572111250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.hi) - (1 : Rat))) = N3.frac (4987621538080836687110751751) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (1390631798447 : Int) * (358968917541945400623104 : Int) = (461435858138078168828125 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082F01AtanValue.hi) = N3.frac (461435858138078168828125) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4987621538080836687110751751 : Int) * 358968917541945400623104 + (461435858138078168828125 : Int) * 7179378350838908012462080000) * (7179378350838908012462080000 : Int) = (14216338700842400063673251751 : Int) * 7179378350838908012462080000 * 358968917541945400623104 := rfl
  have hBridge77 : ((q11EdgeS004G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F01AtanValue.hi)) = N3.frac (14216338700842400063673251751) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1435875670167781602492416000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2177212139742 : Int) * 1435875670167781602492416000 ≤ (2843267739308842618463250503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 979149705275952502384099328 rfl
  have hInt80 : (2843267739308842618463250503 : Int) * 1099511627776 < ((2177212139742 : Int)+1) * 1435875670167781602492416000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456725964891829100108316671 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F01AtanValue.lo))) = N3.frac (2177212139742) 1099511627776 := root129_rdn_cert (2177212139742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7179378350838908012462080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2177212140401 : Int)-1) * 7179378350838908012462080000 < (14216338700842400063673251751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6771347036708007897020235775 rfl
  have hInt84 : (14216338700842400063673251751 : Int) * 1099511627776 ≤ (2177212140401 : Int) * 7179378350838908012462080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408031314130900115441844224 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F01AtanValue.hi))) = N3.frac (2177212140401) 1099511627776 := root129_rup_cert (2177212140401 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082F01.g.lo = N3.frac (1088606069871) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2177212139742 : Int) * 549755813888 = (1088606069871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F01AtanValue.lo))) = q11EdgeS004G036082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082F01.g.hi = N3.frac (2177212140401) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2177212140401 : Int) * 1099511627776 = (2177212140401 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F01AtanValue.hi))) = q11EdgeS004G036082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082F01.l.lo = N3.frac (1336966738361) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1336966738361 : Int) * 1099511627776 = (1336966738361 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.lo) = q11EdgeS004G036082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082F01.l.hi = N3.frac (1336966738565) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1336966738565 : Int) * 1099511627776 = (1336966738565 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F01LogValue.hi) = q11EdgeS004G036082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082F01.a.lo = N3.frac (1390631798445) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1390631798445 : Int) * 1099511627776 = (1390631798445 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G036082F01AtanValue.lo = q11EdgeS004G036082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082F01.a.hi = N3.frac (1390631798447) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1390631798447 : Int) * 1099511627776 = (1390631798447 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G036082F01AtanValue.hi = q11EdgeS004G036082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082F01_exact : edge (q11EdgeS004G036082X + frequencyEdge 1) q11EdgeS004G036082Y = q11EdgeS004G036082F01 := by
  rw [q11EdgeS004G036082F01U_exact]
  exact q11EdgeS004G036082F01AtU_exact

end Li2Lean.P0.Q11Data
end
